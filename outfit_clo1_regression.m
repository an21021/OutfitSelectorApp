function results = outfit_clo1_regression(dataFile,surveyThickness)
% CLO1: clothing thickness versus shoulder-to-hip WIDTH ratio.
% RUN: outfit_clo1_regression
% OPTIONAL: outfit_clo1_regression("measurements.csv",3)
% CSV columns: clothing_thickness (1..5), shoulder_hip_ratio (positive).
% Larger shoulder/hip ratio -> thinner clothes is a PROPOSED STYLE RULE,
% not a measured relationship, fitting guarantee, or implemented selector rule.
% The shoulder width is the upper-torso measurement here, NOT torso length.
% Thickness 1..5 is the project's rubric scale, not millimeters or GSM.
%
% CURRENT select_clothes.m matches thickness to the survey target. It does
% not use shoulder/hip ratio to set thickness. This separate file compares
% that survey target with the proposed rule; it does not edit the app.
% For a single thickness feature, its normalized squared mismatch is
% ((thickness-surveyThickness)/4)^2. The selector also combines other active
% features, reliability and category priorities; this is not the full score.
%
% [CLO1] Linear, exponential and power fits; semi-log/log-log transforms;
% polyfit, polyval, residuals, original-scale R^2 and visualization.
% Default pairs are ASSUMED EXAMPLES, not measurements from the clothing CSV.
% The catalog does not provide validated body ratios paired with thickness.
% MATLAB execution must be checked in your account.

%% 1. Load pairs or use clearly labeled example styling preferences
if nargin<2, surveyThickness=3; end
assert(isnumeric(surveyThickness) && isreal(surveyThickness) && ...
    isscalar(surveyThickness) && isfinite(surveyThickness) && ...
    surveyThickness>=1 && surveyThickness<=5,'Survey thickness must be 1..5.');
if nargin<1 || strlength(string(dataFile))==0
    thickness = [1; 1.5; 2; 2.5; 3; 3.5; 4; 4.5; 5];
    ratio = [1.55; 1.44; 1.32; 1.22; 1.14; 1.04; .98; .89; .84];
    dataLabel = 'ASSUMED STYLE EXAMPLES - not measured or validated';
else
    raw = readtable(dataFile);
    assert(all(ismember({'clothing_thickness','shoulder_hip_ratio'}, ...
        raw.Properties.VariableNames)), 'CSV needs clothing_thickness and shoulder_hip_ratio.');
    thickness = raw.clothing_thickness;
    ratio = raw.shoulder_hip_ratio;
    dataLabel = 'User-supplied preference pairs - not independently validated';
end

%% 2. Clean the paired observations
valid = isfinite(thickness) & thickness>=1 & thickness<=5 & isfinite(ratio) & ratio>0;
fprintf('Valid paired observations: %d of %d\n',sum(valid),numel(ratio));
thickness = thickness(valid);
ratio = ratio(valid);
[thickness,order] = sort(thickness);
ratio = ratio(order);
assert(numel(unique(thickness))>=3,'Need three distinct positive thickness values.');

%% 3. Fit models, with THICKNESS as x and SHOULDER/HIP RATIO as y
% [CLO1 - LINEAR] ratio = m*thickness + intercept.
pLinear = polyfit(thickness,ratio,1);
fitLinear = polyval(pLinear,thickness);
% [CLO1 - EXPONENTIAL] ratio = a*exp(b*thickness).
% Linearize: log(ratio) = b*thickness + log(a).
pExp = polyfit(thickness,log(ratio),1);
a = exp(pExp(2)); b = pExp(1);
fitExp = a*exp(b*thickness);
% [CLO1 - POWER] ratio = h*thickness^d.
% Linearize: log(ratio) = d*log(thickness) + log(h).
pPower = polyfit(log(thickness),log(ratio),1);
h = exp(pPower(2)); d = pPower(1);
fitPower = h*thickness.^d;

%% 4. Evaluate on the SAME pairs, in original ratio units
% [CLO1 - RESIDUALS / R^2] residual = observed ratio - fitted ratio.
[R2linear,resLinear] = fit_quality(ratio,fitLinear);
[R2exp,resExp] = fit_quality(ratio,fitExp);
[R2power,resPower] = fit_quality(ratio,fitPower);
fprintf('\n%s\n',dataLabel);
fprintf('Linear: ratio = %.4f*thickness + %.4f; R^2 = %.5f\n',pLinear(1),pLinear(2),R2linear);
fprintf('Exponential: ratio = %.4f*exp(%.4f*thickness); R^2 = %.5f\n',a,b,R2exp);
fprintf('Power: ratio = %.4f*thickness^(%.4f); R^2 = %.5f\n',h,d,R2power);
fprintf('Log-linear fits minimize log-scale residuals; reported R^2 uses original ratio units.\n');
fprintf('R^2 evaluates these pairs only, not styling quality or performance on new users.\n');

%% 5. Compare the current survey target with the PROPOSED ratio-based target
% The default value 3 is an example; supply the real survey thickness as input.
% This file does not automatically read a person's current survey answers.
x = linspace(min(thickness),max(thickness),201).';
ratioGrid = linspace(min(ratio),max(ratio),101).';
proposedThickness = NaN(size(ratioGrid));
if b<0
    % Invert the fitted exponential: thickness = log(ratio/a)/b.
    % This is an illustrative inverse, not regression of thickness on ratio.
    proposedThickness = log(ratioGrid/a)/b;
    proposedThickness = min(max(thickness),max(min(thickness),proposedThickness));
else
    warning('These pairs do not support the proposed decreasing exponential rule.');
end
currentTarget = surveyThickness*ones(size(ratioGrid));
currentThicknessMismatch = ((x-surveyThickness)/4).^2;

%% 6. Show the required CLO1 visuals with explicit axes
figure('Name','CLO1: Thickness and shoulder-to-hip ratio','Position',[70 70 1200 800]);
subplot(2,3,1);
plot(thickness,ratio,'ko',x,polyval(pLinear,x),'b-', ...
    x,a*exp(b*x),'r-',x,h*x.^d,'g--');
xlabel('Clothing thickness (1=thin, 5=thick)');
ylabel('Shoulder-to-hip ratio (shoulder width / hip width)');
legend('Example/preference pairs','Linear','Exponential','Power','Location','best');
title('Proposed relationship: larger ratio, thinner clothes'); grid on;

subplot(2,3,2);
% [CLO1 - SEMI-LOG TRANSFORM] Straight-line fit in transformed coordinates.
plot(thickness,log(ratio),'ko',x,polyval(pExp,x),'r-');
xlabel('Clothing thickness (1-5)'); ylabel('log(shoulder-to-hip ratio)');
title('Exponential model: semi-log transformation'); grid on;

subplot(2,3,3);
% [CLO1 - LOG-LOG TRANSFORM] Straight-line fit to log(x), log(y).
plot(log(thickness),log(ratio),'ko',log(x),polyval(pPower,log(x)),'g-');
xlabel('log(clothing thickness)'); ylabel('log(shoulder-to-hip ratio)');
title('Power model: log-log transformation'); grid on;

subplot(2,3,4);
plot(thickness,resLinear,'b-o',thickness,resExp,'r-o',thickness,resPower,'g-o');
yline(0,':'); xlabel('Clothing thickness (1-5)'); ylabel('Ratio residual (observed - fitted)');
legend('Linear','Exponential','Power','Location','best'); title('Original-scale residuals'); grid on;

subplot(2,3,5);
bar([R2linear,R2exp,R2power]); xticks(1:3); xticklabels({'Linear','Exponential','Power'});
ylabel('Original-scale R^2'); title('Same observation pairs for all models'); grid on;

subplot(2,3,6);
plot(currentTarget,ratioGrid,'k--',proposedThickness,ratioGrid,'r-','LineWidth',1.5);
xlabel('Clothing thickness target (1-5)'); ylabel('Shoulder-to-hip width ratio');
xlim([1 5]); legend('Current: survey target','Proposed: inverse exponential','Location','best');
title('Survey target stays fixed as body ratio changes'); grid on;
sgtitle({'CLO1: thickness versus shoulder-to-hip width ratio',dataLabel});

%% 7. Return the fits, errors and clearly separated targets
results = struct('data_label',dataLabel,'linear_coefficients',pLinear, ...
    'exponential_a',a,'exponential_b',b,'power_h',h,'power_d',d, ...
    'R2',[R2linear,R2exp,R2power],'survey_thickness',surveyThickness);
results.observations = table(thickness,ratio,fitLinear,fitExp,fitPower, ...
    'VariableNames',{'thickness','shoulder_hip_ratio','linear_fit','exponential_fit','power_fit'});
results.residuals = struct('linear',resLinear,'exponential',resExp,'power',resPower);
results.target_comparison = table(ratioGrid,currentTarget,proposedThickness, ...
    'VariableNames',{'shoulder_hip_ratio','current_survey_target','proposed_target'});
results.current_single_feature_mismatch = table(x,currentThicknessMismatch, ...
    'VariableNames',{'thickness','normalized_squared_mismatch'});
end

function [R2,residual] = fit_quality(y,predicted)
% [CLO1] Evaluate in the original shoulder/hip ratio scale.
residual = y-predicted;
SSE = sum(residual.^2);
SST = sum((y-mean(y)).^2);
if SST>0, R2=1-SSE/SST; else, R2=NaN; end
end
