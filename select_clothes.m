function result = select_clothes(requestFile, catalogFile, outputFile)
% SELECT_CLOTHES: survey -> clothing matrix -> scores -> outfit combinations.
% Keep this file named select_clothes.m beside outfit_app.py and the database ZIP.
%
% NORMAL RUN (same command as before; also draws the course figures):
%   select_clothes
%   select_clothes("request.json", "clothing_catalog.csv", "matlab_results.json")
% COURSE DEMONSTRATION, without survey/catalog files:
%   select_clothes("demo")
% BUILD + RUN THE SIMULINK MODEL (requires Simulink access):
%   select_clothes("simulink")
% NUMERICAL CHECKS:
%   select_clothes("selftest")
%
% SKILL KEY -- comments mark the actual operations, not just a topic list:
% [S1] 1D construction/indexing: colon, end, linspace, logspace, grow/delete.
% [S2] Element-wise operations, comparisons and logical indexing.
% [S3] Matrices: dimensions, concatenation, transpose, reshape and indexing.
% [S4] ODEs: first-order linear and second-order nonlinear; ode45 and plots.
% [S5] CLO1: linear/power/exponential fits, transforms, residuals, R^2, plots.
% [S6] CLO3: executable Simulink block model, nonlinear feedback, simulation.
% [S7] Linear algebra: matrix multiplication, A\b, rref, eig, least squares.
% [S8] Branches: if / elseif / else / switch, comparisons, && / || / ~.
%
% MODEL LIMIT: coverage is an estimated covered fraction of torso/arms/legs.
% It is NOT verified whole-body exposure. Example cooling values below are
% chosen teaching assumptions, NOT measurements or a validated thermal model.
% Fabric, wind, activity and layers also matter. No body temperature predicted.
% Python still supplies survey numbers and displays MATLAB-selected IDs only.
% Base MATLAB runs ranking, regressions and ODEs. Only S6 requires Simulink.
% BUILD CHECKS: MATLAB grammar parsed; 13 independent Python/SciPy reference
% checks passed. Actual MATLAB/Simulink execution was unavailable here. Run
% selftest, a real survey request and simulink in your MATLAB Online account.
% Reference: mathworks.com/help/matlab/ref/ode45.html
% Reference: mathworks.com/help/simulink/ug/approach-modeling-programmatically.html

%% 0. Choose normal run or a course demonstration
% [S8] nargin and if select defaults; switch chooses one command.
if nargin == 1
    switch lower(string(requestFile))
        case "selftest"
            result = selftest();
            return
        case "demo"
            model = coverage_model();
            result = course_analysis([], [], model, true);
            return
        case "simulink"
            result = make_simulink_model();
            return
    end
end
if nargin < 1
    requestFile = "request.json";
end
if nargin < 2
    catalogFile = "clothing_catalog.csv";
end
if nargin < 3
    outputFile = "matlab_results.json";
end

%% 1. Import the survey and numerical clothing table
q = jsondecode(fileread(requestFile));
T = readtable(catalogFile, 'TextType', 'string', 'Encoding', 'UTF-8');
assert(string(q.schema_version) == "4.0", 'Export a new request from Python.');
% [S1,S3] Build feature labels and reshape input vectors into one row.
names = reshape(string(q.feature_names), 1, []);
expected = feature_names();
assert(isequal(names, expected), 'Survey and catalog feature order differs.');
% [S1,S3] Colon generates 1:51; curly indexing extracts two numeric matrices.
X = double(T{:, cellstr(compose("f_%02d", 1:51))});
R = double(T{:, cellstr(compose("r_%02d", 1:51))});
target = reshape(double(q.target), 1, []);
active = reshape(logical(q.active), 1, []);
groups = reshape(double(q.group_ids), 1, []);
priority = reshape(double(q.priority), 1, []);
% [S2,S3,S8] Dimensions, comparisons and logical AND validate matrix inputs.
assert(size(X,2) == 51 && numel(target) == 51 && numel(active) == 51, 'Expected 51 features.');
assert(numel(groups) == 51 && numel(priority) == 9, 'Expected nine scoring groups.');
assert(all(isfinite(X(:))) && all(isfinite(R(:))) && all(isfinite(target)), 'Inputs must be finite.');
assert(all(isfinite(priority)) && all(priority >= 0), 'Priorities must be finite and nonnegative.');
assert(all(X(:)>=0 & X(:)<=1) && all(R(:)>=0 & R(:)<=1), 'Catalog values must be 0..1.');
assert(all(target>=0 & target<=1), 'Survey targets must be 0..1.');
assert(all(groups>=1 & groups<=9 & groups==round(groups)), 'Invalid scoring group IDs.');

%% 2. Fit the coverage curve, then score individual garments
% [S5,S7] The fitted exponential parameter is USED in coverage scoring.
% More coverage -> larger warmth INDEX, with diminishing marginal increases.
model = coverage_model();
itemScores = score_rows(X, R, target, active, groups, priority, model);

%% 3. Filter by style and choose the required outfit pieces
options = q.options;
gender = string(options.gender);
% [S8] if / elseif / else implement the catalog-style restriction.
if gender == "All adults"
    allowed = ["Men", "Women", "Unisex"];
elseif gender == "Unisex"
    allowed = "Unisex";
else
    allowed = [gender, "Unisex"];
end
% [S8] switch selects the outfit structure.
switch string(options.mode)
    case "separates"
        slots = ["top", "bottom", "shoes"];
    case "onepiece"
        slots = ["onepiece", "shoes"];
    otherwise
        error('Choose separates or onepiece.');
end
% [S1,S8] Resize a string vector using end+1, based on optional choices.
if options.layer
    slots(end+1) = "outerwear";
end
if options.accessory
    slots(end+1) = "accessory";
end
sets = cell(1, numel(slots));
choices = struct();
for s = 1:numel(slots)  % [S1] Traverse vector indices with colon.
    slot = slots(s);
    % [S2] Combined logical conditions select rows of the clothing table.
    rows = find(T.slot == slot & ismember(T.gender, allowed));
    assert(~isempty(rows), 'No clothes for a requested slot; change the style/options.');
    % [S3] Concatenate score/ID columns to sort, with ID breaking ties.
    [~, order] = sortrows([-itemScores(rows), double(T.id(rows))], [1 2]);
    rows = rows(order);
    picked = [];
    keys = strings(0,1);
    for j = reshape(rows, 1, [])  % [S3] Traverse a row-shaped index vector.
        key = T.article_type(j) + "|" + T.color(j);
        % [S2,S8] Keep at most three items with the same type/color.
        if nnz(keys == key) >= 3
            continue
        end
        picked(end+1) = j;        % [S1] Grow numeric vector.
        keys(end+1,1) = key;      % [S1] Grow column string vector.
        if numel(picked) == 24    % [S8] Stop a shortlist at 24.
            break
        end
    end
    % [S8] An explicitly locked item overrides the automatic shortlist.
    if isfield(options.locked, char(slot))
        locked = find(T.id == options.locked.(char(slot)) & T.slot == slot & ismember(T.gender,allowed));
        assert(numel(locked) == 1, 'A locked item is unavailable for this style.');
        picked = [locked, picked(picked ~= locked)]; % [S1,S2] Prepend, logical selection.
        picked = picked(1:min(24,end));              % [S1] Range, end, trim.
        sets{s} = locked;
    else
        limit = 8;
        if ismember(slot, ["shoes", "outerwear", "accessory"])
            limit = 3;
        end
        sets{s} = picked(1:min(limit,numel(picked)));
    end
    choices.(char(slot)) = num2cell(double(T.id(picked)));
end

%% 4. Build an outfit matrix: each row is one combination
% [S1,S3] Simple nested loops form one row for each combination.
combinations = combination_rows(sets);
% [S8] Limit runtime for many optional pieces, retaining repeatable sampling.
if size(combinations,1) > 512
    oldRandomState = rng;
    rng(double(options.seed), 'twister');
    rows = sort(randperm(size(combinations,1),512));
    combinations = combinations(rows,:); % [S3] Multi-row, all-column selection.
    rng(oldRandomState);
end
n = size(combinations,1);
outX = zeros(n,51);
outR = zeros(n,51);
for j = 1:n
    [outX(j,:), outR(j,:)] = outfit_features(T,combinations(j,:),X,R,names);
end
[scores, distances, evidence, knownFraction] = score_rows(outX,outR,target,active,groups,priority,model);

%% 5. Select up to 36 varied looks
selected = [];
remaining = (1:n).'; % [S1,S3] Colon constructs a row; transpose makes a column.
for j = 1:min(36,n)
    penalty = zeros(numel(remaining),1);
    for k = reshape(selected,1,[])
        % [S2,S3] Compare matrix rows; .^ squares each overlap independently.
        overlap = mean(combinations(remaining,:) == combinations(k,:),2);
        penalty = max(penalty,9*overlap.^2);
    end
    [~, order] = sortrows([-(scores(remaining)-penalty), -knownFraction(remaining), remaining],[1 2 3]);
    best = remaining(order(1));
    selected(end+1) = best;             % [S1] Add an element.
    remaining(remaining == best) = [];   % [S1,S2] Remove it by logical indexing.
end

%% 6. Write the same JSON format expected by the Python viewer
looks = cell(numel(selected),1);
for j = 1:numel(selected)
    k = selected(j);
    items = struct();
    for s = 1:numel(slots)
        items.(char(slots(s))) = double(T.id(combinations(k,s)));
    end
    looks{j} = struct('id',sprintf('look_%03d',k),'items',items, ...
        'score',round(scores(k),1),'group_distances',distances(k,:), ...
        'group_evidence',evidence(k,:),'evidence',knownFraction(k));
end
result = struct('schema_version','4.0','processor','MATLAB','job_id',q.job_id, ...
    'catalog_sha256',q.catalog_sha256,'candidate_count',n,'slots',{cellstr(slots)}, ...
    'choices',choices,'looks',{looks},'note', ...
    'MATLAB selected these outfits. Coverage uses a diminishing-return exponential teaching model; sizes and thermal traits are unverified.');
jsonText = jsonencode(result);
fid = fopen(outputFile,'w','n','UTF-8');
assert(fid >= 0, 'Cannot create output JSON.');
fprintf(fid,'%s',jsonText);
fclose(fid);
fprintf('MATLAB processed %d products, %d combinations; wrote %d looks to %s\n',height(T),n,numel(looks),outputFile);

%% 7. Explain the calculations with fits, matrices, ODEs and figures
% [S4,S5,S7] This analysis runs with actual candidate outfits on a normal run.
% It never replaces MATLAB's nonlinear outfit scores with a regression model.
course_analysis(outX, scores, model, true);
fprintf('For the S6 block diagram and simulation, run select_clothes("simulink").\n');
end

function names = feature_names()
% [S1,S3] Construct and concatenate the 51 labels in Python/catalog order.
names = ["era_1950s","era_1960s","era_1970s","era_1980s","era_1990s", ...
    "era_2000s","era_2010s","era_contemporary","weather_hot","weather_warm", ...
    "weather_mild","weather_cool","weather_cold","season_spring","season_summer", ...
    "season_fall","season_winter","condition_dry","condition_rain","condition_wind", ...
    "condition_snow","warmth","temperature_c","fit_slim","fit_regular","fit_relaxed", ...
    "fit_oversized","fabric_thickness_preference","pants_shirt_ratio"];
for p = 1:4
    names = [names,"palette_"+p+"_hue_x","palette_"+p+"_hue_y", ...
        "palette_"+p+"_saturation","palette_"+p+"_lightness"]; %#ok<AGROW>
end
names = [names,"lightness_contrast","formality","visual_roughness","visual_sheen","rigidity","coverage"];
end


function combinations = combination_rows(sets)
% [S1,S3] Extend a matrix one garment slot at a time using basic loops.
combinations = zeros(1,0);
for slot = 1:numel(sets)
    previous = combinations;
    choices = sets{slot};
    combinations = zeros(size(previous,1)*numel(choices),slot);
    row = 0;
    for j = 1:size(previous,1)
        for k = 1:numel(choices)
            row = row+1;
            combinations(row,1:slot-1) = previous(j,:); % [S3] Copy prior columns.
            combinations(row,slot) = choices(k);      % [S1,S3] Append one choice.
        end
    end
end
end

function [scores,D,E,knownFraction] = score_rows(X,R,target,active,groups,priority,model)
% [S2,S3] Row-wise evidence-weighted distances; unknown traits get zero weight.
n = size(X,1);
D = zeros(n,9);
E = zeros(n,9);
requested = false(1,9);
for group = 1:9
    columns = groups == group & active; % [S2] Combined logical conditions.
    requested(group) = any(columns);
    if group == 5 || ~any(columns)       % [S8] Color has a separate rule below.
        continue
    end
    values = X(:,columns);              % [S3] All rows, selected columns.
    desired = target(columns);          % [S1,S2] Logical vector indexing.
    if group == 9                       % [S8] Nonlinear COVERAGE matching.
        % [S5] Transform both clothing and survey with the SAME fitted curve.
        % Coverage is 0..1; derivative shrinks as coverage approaches 1.
        values = coverage_response(values,model);
        desired = coverage_response(desired,model);
    end
    weights = R(:,columns);
    denominator = sum(weights,2);
    difference = values - desired;      % [S2] Row target expands over outfits.
    squaredError = difference.^2;       % [S2] Element-wise power.
    D(:,group) = divide(sum(squaredError.*weights,2),denominator);
    E(:,group) = divide(denominator,sum(weights>0,2));
end

% Compare each garment color to the nearest requested palette color.
% [S1,S3] Index, reshape and transpose four groups of four color columns.
colorColumns = find(groups == 5);
assert(numel(colorColumns) == 17, 'Expected 17 color columns.');
palettes = reshape(colorColumns(1:16),4,4).';
desiredColors = find(all(active(palettes),2));
numerator = zeros(n,1);
weightTotal = zeros(n,1);
if ~isempty(desiredColors)               % [S8] Skip unrequested palette.
    for slot = 1:4
        columns = palettes(slot,:);
        weights = min(R(:,columns),[],2);
        nearest = inf(n,1);
        for targetSlot = reshape(desiredColors,1,[])
            difference = X(:,columns) - target(palettes(targetSlot,:));
            nearest = min(nearest,mean(difference.^2,2)); % [S2] Squared error.
        end
        numerator = numerator + nearest.*weights;
        weightTotal = weightTotal + weights;
    end
end
paletteDistance = divide(numerator,weightTotal);
paletteEvidence = divide(weightTotal,sum(R(:,palettes(:,1))>0,2));
contrastEvidence = R(:,colorColumns(end))*double(active(colorColumns(end)));
contrastDistance = (X(:,colorColumns(end))-target(colorColumns(end))).^2;
denominator = paletteEvidence + contrastEvidence;
D(:,5) = divide(paletteDistance.*paletteEvidence + contrastDistance.*contrastEvidence,denominator);
E(:,5) = divide(denominator,double(paletteEvidence>0)+double(contrastEvidence>0));
% [S2,S3] Multiply by group priorities and reduce columns to one score per row.
weights = E.*priority;
denominator = sum(weights,2);
scores = zeros(n,1);
known = denominator > 0;
meanError = divide(sum(D.*weights,2),denominator);
scores(known) = 100*(1-sqrt(min(1,max(0,meanError(known)))));
knownFraction = min(1,divide(denominator,sum(priority(requested))));
end

function answer = divide(numerator,denominator)
% [S2,S8] Avoid divide-by-zero: no evidence -> zero contribution.
answer = zeros(size(numerator));
if isscalar(denominator)
    if denominator > 0
        answer = numerator/denominator;
    end
else
    known = denominator > 0;
    answer(known) = numerator(known)./denominator(known); % [S2] Logical ./.
end
end


function [x,r] = outfit_features(T,idx,X,R,names)
% [S2,S3] Combine garment rows using evidence-weighted averages.
weights = R(idx,:);
r = divide(sum(weights,1),sum(weights>0,1));
x = divide(sum(X(idx,:).*weights,1),sum(weights,1));
clothes = idx(T.master_category(idx)=="Apparel");
if isempty(clothes)                      % [S8] Fallback for missing category.
    clothes = idx;
end
keys = ["warmth","thickness","formality","roughness","sheen","rigidity"];
features = ["warmth","fabric_thickness_preference","formality","visual_roughness","visual_sheen","rigidity"];
for k = 1:numel(keys)
    rows = clothes;
    if keys(k)=="formality"              % [S8] Shoes can affect formality too.
        rows = idx;
    end
    values = T.(char(keys(k)))(rows);
    evidence = T.(char(keys(k)+"_e"))(rows);
    valid = isfinite(values) & evidence>0; % [S2] Reject unknown trait values.
    column = find(names==features(k));
    x(column) = 0;
    r(column) = 0;
    if any(valid)                       % [S8] Only known estimates contribute.
        if keys(k)=="warmth"
            value = max(values(valid));
        else
            value = mean(values(valid));
        end
        scale = 4;
        if keys(k)=="formality"
            scale = 9;
        end
        x(column) = (value-1)/scale;
        r(column) = min(evidence(valid));
    end
end
% [S1,S3] Four consecutive columns store each selected garment's color.
colors = find(startsWith(names,"palette_"));
x(colors) = 0;
r(colors) = 0;
for k = 1:min(4,numel(idx))
    row = idx(k);
    values = [T.hue_x(row),T.hue_y(row),T.saturation(row),T.lightness(row)];
    if all(isfinite(values)) && T.color_e(row)>0  % [S8] Require known color.
        columns = colors((k-1)*4+(1:4));
        x(columns) = values;
        r(columns) = T.color_e(row);
    end
end
top = idx(T.slot(idx)=="top");            % [S2] Logical selection by slot.
bottom = idx(T.slot(idx)=="bottom");
pair = [];
if ~isempty(top) && ~isempty(bottom)      % [S8] Contrast between separate pieces.
    pair = [top(1),bottom(1)];
else
    onepiece = idx(T.slot(idx)=="onepiece");
    shoes = idx(T.slot(idx)=="shoes");
    if ~isempty(onepiece) && ~isempty(shoes)
        pair = [onepiece(1),shoes(1)];
    end
end
column = find(names=="lightness_contrast");
x(column) = 0;
r(column) = 0;
if numel(pair)==2 && all(isfinite(T.lightness(pair))) && all(T.color_e(pair)>0)
    x(column) = abs(diff(T.lightness(pair))); % [S1,S2] Consecutive difference.
    r(column) = min(T.color_e(pair));
end
% [S3,S7] Covered torso/arms/legs times reference region weights.
column = find(names=="coverage");
x(column) = 0;
r(column) = 0;
regions = NaN(1,3);
regionNames = ["torso","arms","legs"];
for k = 1:3
    values = T.(char(regionNames(k)))(clothes);
    values = values(isfinite(values));  % [S2] Logical indexing removes unknowns.
    if ~isempty(values)                 % [S8] At least one covering garment.
        regions(k) = max(values);
    end
end
if all(isfinite(regions))
    x(column) = regions*[.4;.2;.4];       % [S7] Row times column -> scalar.
    r(column) = .15;                     % Low reliability: generic body template.
end
% [S2,S8] Proportion estimate applies only to a top/bottom pair.
column = find(names=="pants_shirt_ratio");
x(column) = 0;
r(column) = 0;
if ~isempty(top) && ~isempty(bottom)
    hem = T.top_hem(top(1));
    start = T.bottom_start(bottom(1));
    finish = T.bottom_end(bottom(1));
    if isfinite(hem) && hem>0 && isfinite(start) && isfinite(finish)
        ratio = max(0,finish-max(start,hem))/hem;
        x(column) = (ratio-.5)/2.5;
        r(column) = .15;
    end
end
x = min(1,max(0,x));                     % [S2] Clamp numeric arrays to 0..1.
r = min(1,max(0,r));
end


function model = coverage_model()
%% S5. Fit an exponential to ASSUMED example values, like the hackathon fit
% These rounded anchors encode a proposed behavior, NOT experimental data.
% c = estimated covered fraction; loss = dimensionless remaining-loss proxy.
% They can later be replaced with suitable measured data before calibration.
% [S1] Construct two column vectors. Coverage 0 means maximum exposure.
c = [0; .2; .4; .6; .8; 1];
loss = [1; .55; .30; .17; .09; .05];
% [S2] Logarithms require positive loss values; filter with a logical vector.
valid = isfinite(c) & isfinite(loss) & loss>0;
c = c(valid);
loss = loss(valid);
% [S5] Linear model: loss = slope*c + intercept.
pLinear = polyfit(c,loss,1);
linearPrediction = polyval(pLinear,c);
% [S5] Exponential linearization: log(loss) = b*c + log(a).
pExp = polyfit(c,log(loss),1);
a = exp(pExp(2));
b = pExp(1);
exponentialPrediction = a*exp(b*c);
% [S5] Power linearization: log(loss) = d*log(c) + log(h).
% c=0 is excluded ONLY for the power model (log(0) is undefined).
positive = c > 0;
pPower = polyfit(log(c(positive)),log(loss(positive)),1);
h = exp(pPower(2));
d = pPower(1);
powerPrediction = h*c(positive).^d;
% [S5] Residuals and R^2 use the ORIGINAL loss scale, not log(loss).
[linearR2,linearResidual] = fit_quality(loss,linearPrediction);
[exponentialR2,exponentialResidual] = fit_quality(loss,exponentialPrediction);
[powerR2,powerResidual] = fit_quality(loss(positive),powerPrediction);
% [S7,S3] Overdetermined least squares; A has six rows and two columns.
% coef(1)=intercept; coef(2)=slope. This independently checks polyfit.
A = [ones(size(c)),c];
coef = A\log(loss);
normalMatrix = A.'*A;                    % [S3,S7] Transpose, matrix multiply.
normalRightSide = A.'*log(loss);
reducedSystem = rref([normalMatrix,normalRightSide]); % [S3,S7] Augment + rref.
assert(norm([coef(2);coef(1)]-pExp(:))<1e-9, 'Least-squares checks differ.');
assert(norm(reducedSystem(:,end)-coef)<1e-9, 'rref solution differs.');
% [S8] A negative decay slope produces increasing, saturating warmth.
assert(b<0, 'Example loss must decay as coverage rises.');
model = struct('c',c,'loss',loss,'a',a,'b',b,'k',-b, ...
    'pLinear',pLinear,'pPower',pPower,'positive',positive, ...
    'linearR2',linearR2,'exponentialR2',exponentialR2,'powerR2',powerR2, ...
    'linearResidual',linearResidual,'exponentialResidual',exponentialResidual, ...
    'powerResidual',powerResidual,'leastSquares',coef,'reducedSystem',reducedSystem);
end

function warmth = coverage_response(coverage,model)
% [S2,S5] Normalized saturating exponential, used by actual outfit scoring.
% W(c)=(1-exp(-k*c))/(1-exp(-k)); W(0)=0, W(1)=1, W''(c)<0.
% Amplitude a cancels in this normalization. exp uses natural base e.
c = min(1,max(0,coverage));
warmth = (1-exp(-model.k*c))/(1-exp(-model.k));
end

function [R2,residual] = fit_quality(y,predicted)
% [S2,S5] Compute residuals and R^2 in the original units.
residual = y-predicted;
SSE = sum(residual.^2);
SST = sum((y-mean(y)).^2);
if SST > 0                             % [S8] Constant data has undefined R^2.
    R2 = 1-SSE/SST;
else
    R2 = NaN;
end
end

function p = response_parameters()
% Chosen display-response parameters; seconds are simulation time only.
p = struct('tau',2,'omega',1,'zeta',.8,'beta',.2,'duration',20,'coverage',.8);
end

function report = course_analysis(outX,scores,model,showFigures)
%% S1 / S4. ODE response of a DISPLAYED warmth index after changing clothes
% This is a UI/feedback demonstration, not a human thermoregulation model.
p = response_parameters();
u = coverage_response(p.coverage,model);
% [S1] linspace gives evenly spaced times; logspace spans time constants.
time = linspace(0,p.duration,201);
tauValues = logspace(-1,1,9);             % 0.1 to 10 seconds.
% [S4] First-order LINEAR ODE: z'=(u-z)/tau, initial condition z(0)=0.
% Physical analogy: a first-order sensor/filter following a new input.
linearODE = @(t,z) (u-z)/p.tau;
solverOptions = odeset('RelTol',1e-7,'AbsTol',1e-9);
[t1,z] = ode45(linearODE,time,0,solverOptions);
analytic = u*(1-exp(-t1/p.tau));
% [S4] Second-order NONLINEAR: y''=omega^2*(u-y)-2*zeta*omega*y'-beta*(y')^3.
% Convert to a first-order system: state=[position;velocity]. Initial [0;0].
nonlinearODE = @(t,state) [state(2); ...
    p.omega^2*(u-state(1))-2*p.zeta*p.omega*state(2)-p.beta*state(2)^3];
[t2,state] = ode45(nonlinearODE,time,[0;0],solverOptions);
% [S1,S4] Sweep tau and compute sampled time to remain within 2% of target.
settling = NaN(size(tauValues));
for j = 1:numel(tauValues)
    rhs = @(t,value) (u-value)/tauValues(j);
    [tt,zz] = ode45(rhs,time,0,solverOptions);
    lastOutside = find(abs(zz-u)>.02*abs(u),1,'last');
    if isempty(lastOutside)              % [S8] Settled immediately.
        settling(j) = tt(1);
    elseif lastOutside < numel(tt)       % [S8] First following sampled time.
        settling(j) = tt(lastOutside+1);
    else                                % [S8] NaN means beyond the time window.
        settling(j) = NaN;
    end
end

%% S3 / S7. Feature variation in actual outfit candidates
% In demo mode only, make a clearly labeled synthetic matrix instead.
if isempty(outX)                         % [S8] No files needed for demo.
    c = linspace(0,1,21).';
    features = [c,coverage_response(c,model),.5+.3*sin(2*pi*c)];
    featureLabels = ["Coverage","Coverage warmth index","Example formality"];
    dataLabel = 'SYNTHETIC demo features';
    scoreSpan = [];
else
    % [S3] Multiple column selection: actual warmth, formality and coverage.
    features = outX(:,[22 47 51]);
    featureLabels = ["Warmth estimate","Formality estimate","Coverage estimate"];
    dataLabel = 'Actual outfit candidates (rubric estimates)';
    scoreSpan = [min(scores),max(scores)];
end
% [S3,S7] Center each column; covariance is computed with matrix multiplication.
centered = features-mean(features,1);
C = centered.'*centered/max(1,size(features,1)-1);
[V,L] = eig(C);                          % [S7] Eigenvectors and eigenvalues.
[eigenvalues,order] = sort(diag(L),'descend');
V = V(:,order);
coordinates = centered*V;                % [S7] Project onto variation axes.
report = struct('coverage_model',model,'time',t1,'linear_response',z, ...
    'nonlinear_response',state,'tau_values',tauValues,'settling_seconds',settling, ...
    'covariance',C,'eigenvalues',eigenvalues,'eigenvectors',V, ...
    'principal_coordinates',coordinates,'feature_labels',featureLabels, ...
    'score_range',scoreSpan,'data_label',dataLabel);
fprintf('\nCOURSE ANALYSIS -- illustrative thermal assumptions, not measured calibration\n');
fprintf('Assumed remaining loss: %.4f*exp(%.4f*coverage)\n',model.a,model.b);
fprintf('Original-scale R^2: linear %.4f; exponential %.4f; power %.4f\n',model.linearR2,model.exponentialR2,model.powerR2);
fprintf('Power R^2 uses only coverage>0, so it has a different sample set.\n');
fprintf('Least squares [intercept;slope]: %.5f, %.5f\n',model.leastSquares);
disp('rref([A''*A, A''*log(loss)]):');
disp(model.reducedSystem);
disp('Feature covariance eigenvalues (not model accuracy):');
disp(eigenvalues);
if ~showFigures                         % [S8] Self-test avoids figure windows.
    return
end

%% S5. Graphics showing curve fits and their limitations
c = linspace(0,1,201);                  % [S1] Dense row vector for smooth plots.
positiveC = c(c>0);                    % [S2] Logical indexing before logarithm.
figure('Name','Coverage model and regression','Position',[70 70 1100 750]);
subplot(2,2,1);
plot(100*c,coverage_response(c,model),'b-','LineWidth',2);
xlabel('Estimated covered fraction (%)'); ylabel('Dimensionless warmth index');
title('Assumed diminishing returns: NOT measured heat'); grid on;
subplot(2,2,2);
plot(model.c,model.loss,'ko',c,polyval(model.pLinear,c),'b-', ...
    c,model.a*exp(model.b*c),'r-',positiveC,exp(model.pPower(2))*positiveC.^model.pPower(1),'g--');
xlabel('Covered fraction'); ylabel('Assumed remaining-loss proxy');
legend('Example anchors','Linear','Exponential','Power','Location','best');
title('Original-scale fits (power excludes zero)'); grid on;
subplot(2,2,3);
% [S5] semilogy displays exponential straight-line behavior.
semilogy(model.c,model.loss,'ko',c,model.a*exp(model.b*c),'r-');
xlabel('Covered fraction'); ylabel('Loss proxy (log axis)');
title(sprintf('Semi-log: exponential R^2 = %.4f',model.exponentialR2)); grid on;
subplot(2,2,4);
% [S5] loglog displays the linearized power-law relationship.
loglog(model.c(model.positive),model.loss(model.positive),'ko', ...
    positiveC,exp(model.pPower(2))*positiveC.^model.pPower(1),'g-');
xlabel('Coverage (log axis)'); ylabel('Loss proxy (log axis)');
title(sprintf('Log-log: power R^2 = %.4f',model.powerR2)); grid on;
sgtitle('CLO1: fits to chosen example values, not thermal measurements');

figure('Name','ODEs and linear algebra','Position',[110 100 1150 800]);
subplot(2,3,1);
plot(model.c,model.linearResidual,'b-o',model.c,model.exponentialResidual,'r-o', ...
    model.c(model.positive),model.powerResidual,'g-o');
yline(0,':'); xlabel('Covered fraction'); ylabel('Original-scale residual');
legend('Linear','Exponential','Power','Location','best'); title('Regression residuals'); grid on;
subplot(2,3,2);
plot(t1,z,'b-',t1,analytic,'k--',t2,state(:,1),'r-');
yline(u,':'); xlabel('Simulation time (s)'); ylabel('Displayed index');
legend('First-order ode45','First-order exact','Nonlinear second-order','Target','Location','best');
title('S4: response after changing coverage'); grid on;
subplot(2,3,3);
% [S1,S4] Logarithmic tau values make small and large delays visible.
semilogx(tauValues,settling,'o-'); xlabel('Time constant tau (s)');
ylabel('Sampled 2% settling time (s)'); title('NaN = not settled in 20 s'); grid on;
subplot(2,3,4);
imagesc(features); colorbar; xticks(1:3); xticklabels(featureLabels);
ylabel('Candidate row'); title(dataLabel);
subplot(2,3,5);
bar(eigenvalues); xlabel('Principal axis'); ylabel('Feature variance');
title('S7: covariance eigenvalues'); grid on;
subplot(2,3,6);
scatter(coordinates(:,1),coordinates(:,2),15,'filled');
xlabel('First principal coordinate'); ylabel('Second principal coordinate');
title('S7: centered features times eigenvectors'); grid on;
sgtitle('S3 / S4 / S5 / S7: matrices, regression, ODEs and variation');
end


function result = make_simulink_model()
%% S6. Generate and simulate a REAL second-order nonlinear feedback diagram
% Model: y'' = omega^2*u - omega^2*y - 2*zeta*omega*y' - beta*(y')^3.
% Integrator 1: acceleration -> velocity; Integrator 2: velocity -> position.
% All parameters are saved as numbers IN the model; no base-workspace setup.
% The model is an illustrative display/filter response, not clothing physics.
% MathWorks references: help/simulink/slref/add_block.html and slref/sim.html
if ~license('test','Simulink') || isempty(ver('simulink')) % [S8] Explicit dependency.
    error('S6 needs Simulink access. Enable Simulink in your MATLAB Online account, then run select_clothes("simulink").');
end
model = coverage_model();
p = response_parameters();
u = coverage_response(p.coverage,model);
% [S8] Avoid overwriting an existing model or another open model.
name = 'outfit_response_course';
number = 1;
while bdIsLoaded(name) || isfile([name '.slx'])
    name = sprintf('outfit_response_course_%d',number);
    number = number+1;
end
% [S6] Create the model, set a continuous solver and initial conditions.
load_system('simulink');
new_system(name);
set_param(name,'SolverType','Variable-step','Solver','ode45', ...
    'StopTime',num2str(p.duration),'RelTol','1e-7','AbsTol','1e-9','MaxStep','0.1');
add_block('simulink/Sources/Constant',[name '/Coverage target'], ...
    'Value',num2str(u,17),'Position',[30 125 110 155]);
add_block('simulink/Math Operations/Gain',[name '/Input gain'], ...
    'Gain',num2str(p.omega^2),'Position',[145 125 205 155]);
% [S6] Sum represents positive input and three negative feedback terms.
add_block('simulink/Math Operations/Sum',[name '/Acceleration'], ...
    'Inputs','+---','Position',[265 115 295 195]);
add_block('simulink/Continuous/Integrator',[name '/Velocity'], ...
    'InitialCondition','0','Position',[350 130 390 170]);
add_block('simulink/Continuous/Integrator',[name '/Position'], ...
    'InitialCondition','0','Position',[455 130 495 170]);
add_block('simulink/Math Operations/Gain',[name '/Position feedback'], ...
    'Gain',num2str(p.omega^2),'Position',[470 265 540 295]);
add_block('simulink/Math Operations/Gain',[name '/Linear damping'], ...
    'Gain',num2str(2*p.zeta*p.omega),'Position',[350 325 425 355]);
% [S6] The cubic-velocity branch makes the second-order DE nonlinear.
add_block('simulink/User-Defined Functions/Fcn',[name '/Velocity cubed'], ...
    'Expr','u^3','Position',[350 405 425 435]);
add_block('simulink/Math Operations/Gain',[name '/Nonlinear damping'], ...
    'Gain',num2str(p.beta),'Position',[460 405 535 435]);
add_block('simulink/Signal Routing/Mux',[name '/Target and response'], ...
    'Inputs','2','Position',[600 85 620 145]);
add_block('simulink/Sinks/Scope',[name '/Scope'], ...
    'Position',[685 90 735 130]);
add_block('simulink/Sinks/To Workspace',[name '/Save response'], ...
    'VariableName','display_index','SaveFormat','Timeseries', ...
    'Position',[590 195 715 225]);
% [S6] Wires close the feedback loops; Scope shows target and response.
add_line(name,'Coverage target/1','Input gain/1','autorouting','on');
add_line(name,'Input gain/1','Acceleration/1','autorouting','on');
add_line(name,'Acceleration/1','Velocity/1','autorouting','on');
add_line(name,'Velocity/1','Position/1','autorouting','on');
add_line(name,'Position/1','Position feedback/1','autorouting','on');
add_line(name,'Position feedback/1','Acceleration/2','autorouting','on');
add_line(name,'Velocity/1','Linear damping/1','autorouting','on');
add_line(name,'Linear damping/1','Acceleration/3','autorouting','on');
add_line(name,'Velocity/1','Velocity cubed/1','autorouting','on');
add_line(name,'Velocity cubed/1','Nonlinear damping/1','autorouting','on');
add_line(name,'Nonlinear damping/1','Acceleration/4','autorouting','on');
add_line(name,'Coverage target/1','Target and response/1','autorouting','on');
add_line(name,'Position/1','Target and response/2','autorouting','on');
add_line(name,'Target and response/1','Scope/1','autorouting','on');
add_line(name,'Position/1','Save response/1','autorouting','on');
annotation = Simulink.Annotation(name, ...
    'S6: nonlinear second-order DISPLAY response. Two integrators; position, linear velocity and cubic velocity feedback. Initial y=0, velocity=0.');
annotation.Position = [30 20 730 65];
save_system(name,[name '.slx']);
open_system(name);
% [S6] Execute the block diagram, not just draw pseudocode.
simulation = sim(name,'ReturnWorkspaceOutputs','on');
logged = simulation.get('display_index');
% [S4,S6] Independently solve the SAME equation with ode45 for comparison.
rhs = @(t,state) [state(2);p.omega^2*(u-state(1)) ...
    -2*p.zeta*p.omega*state(2)-p.beta*state(2)^3];
[t,z] = ode45(rhs,linspace(0,p.duration,401),[0;0], ...
    odeset('RelTol',1e-9,'AbsTol',1e-11));
% Compare both numerical solutions at the ode45 output times.
blockResponse = interp1(logged.Time,squeeze(logged.Data),t,'linear');
maxError = max(abs(blockResponse-z(:,1)));
assert(all(isfinite(blockResponse)) && maxError<.005, 'ODE/Simulink comparison exceeded tolerance.');
figure('Name','S6: Simulink versus ode45');
plot(logged.Time,squeeze(logged.Data),'b-',t,z(:,1),'r--');
xlabel('Simulation time (s)'); ylabel('Displayed warmth index');
legend('Simulink nonlinear feedback','ode45 same equation','Location','best');
title(sprintf('S6: maximum interpolation comparison error %.3g',maxError)); grid on;
result = struct('model_file',[name '.slx'],'comparison_max_error',maxError, ...
    'note','Executable nonlinear feedback model; illustrative display dynamics.');
fprintf('Saved %s.slx and ran it. Open the Scope block to inspect both signals.\n',name);
end

function result = selftest()
% Numerical checks use no external files and no Simulink license.
model = coverage_model();
assert(model.k>0 && model.exponentialR2>.99, 'Coverage regression failed.');
c = linspace(0,1,101);                    % [S1] Construct a test vector.
w = coverage_response(c,model);
assert(abs(w(1))<1e-12 && abs(w(end)-1)<1e-12, 'Curve endpoints failed.');
assert(all(diff(w)>0) && all(diff(w,2)<0), 'Curve must increase with diminishing returns.');
groups = [ones(1,8),2*ones(1,15),3*ones(1,5),4,5*ones(1,17),6,7,7,8,9];
X = zeros(2,51);
R = zeros(2,51);
target = zeros(1,51);
active = false(1,51);
active(47) = true;
target(47) = 1;
R(:,47) = 1;
X(2,47) = 1;
scores = score_rows(X,R,target,active,groups,ones(1,9),model);
assert(max(abs(scores-[0;100]))<1e-10, 'Known-score check failed.');
[unknown,~,~,evidence] = score_rows(X,zeros(2,51),target,active,groups,ones(1,9),model);
assert(all(unknown==0) && all(evidence==0), 'Missing-evidence check failed.');
% Verify the nonlinear curve participates in actual coverage-group scoring.
X = zeros(2,51); R = X; target(:) = 0; active(:) = false;
active(51) = true; target(51) = .2; R(:,51) = 1; X(:,51) = [.1;.2];
[scores,D] = score_rows(X,R,target,active,groups,ones(1,9),model);
expectedDistance = (coverage_response(.1,model)-coverage_response(.2,model))^2;
assert(abs(D(1,9)-expectedDistance)<1e-12 && abs(scores(2)-100)<1e-10, 'Coverage scoring failed.');
report = course_analysis([],[],model,false);
p = response_parameters();u = coverage_response(p.coverage,model);
exact = u*(1-exp(-report.time/p.tau));
assert(max(abs(report.linear_response-exact))<1e-5, 'First-order ODE check failed.');
assert(abs(report.nonlinear_response(end,1)-u)<.001, 'Nonlinear response did not settle.');
assert(all(report.eigenvalues> -1e-12), 'Covariance eigenvalues must be nonnegative.');
assert(norm(report.eigenvectors.'*report.eigenvectors-eye(3))<1e-10, 'Eigenvectors must be orthonormal.');
result = struct('passed',true,'checks', ...
    'Regression, least squares, rref, saturation, coverage scoring, missing evidence, ODEs and eigenvectors. S6 must be run separately with Simulink.');
disp(result);
end
