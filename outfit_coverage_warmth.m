% OUTFIT_COVERAGE_WARMTH: solve warmth-index versus coverage using ode45.
% RUN: outfit_coverage_warmth
% Standalone MATLAB script. No Python, Simulink or database required.
% Independent variable c is BODY COVERAGE, not time. c ranges from 0 to 1.
% W is an illustrative index, NOT measured felt warmth or body temperature.
% Index 0 = uncovered reference; index 100 = fully covered reference.
% These endpoints do not mean zero warmth or 100 degrees.
% Model shape is an assumption, not calibrated from clothing measurements.

%% 1. Choose the coverage range and model parameters
coverageRange = linspace(0,1,201);
k = 3;                             % Chosen curve shape.
initialWarmth = 0;                  % Initial condition W(0)=0.
% This normalization preserves the earlier curve: W(1)=100.
% limit is the mathematical asymptote, slightly above 100. Our domain ends
% at c=1; we do NOT interpret or plot coverage beyond 100 percent.
limit = 100/(1-exp(-k));

%% 2. Define and solve a first-order linear differential equation
% [ODE MODEL] dW/dc = k*(limit-W).
% The rate of increase gets smaller as W approaches limit.
% [ODE SOLVER] ode45 computes W for coverage 0..1, starting from W=0.
odeFunction = @(c,W) k*(limit-W);
solverOptions = odeset('RelTol',1e-8,'AbsTol',1e-10);
[c,warmthIndex] = ode45(odeFunction,coverageRange,initialWarmth,solverOptions);
coveragePercent = 100*c;

%% 3. Check against the exact solution; plot only the ode45 result
% Exact solution is used ONLY as an independent numerical accuracy check.
exactWarmth = limit*(1-exp(-k*c));
maxError = max(abs(warmthIndex-exactWarmth));
assert(maxError<1e-4,'ODE solution differs from the exact solution.');
assert(abs(warmthIndex(1))<1e-8 && abs(warmthIndex(end)-100)<1e-4);
assert(all(diff(warmthIndex)>0) && all(diff(warmthIndex,2)<0));
figure('Name','Illustrative warmth versus body coverage');
plot(coveragePercent,warmthIndex,'r-','LineWidth',2);
xlabel('Amount of body covered (%)');
ylabel('Relative warmth index (0-100, illustrative)');
title({'Illustrative warmth versus body coverage', ...
    'ode45 example - not measured felt warmth or body temperature'});
xlim([0 100]); ylim([0 100]); grid on;

%% 4. Keep the computed points in the Workspace
curveData = table(coveragePercent,warmthIndex, ...
    'VariableNames',{'body_covered_percent','illustrative_warmth_index'});
fprintf('Calculated using ode45. X: body coverage (%%); Y: illustrative warmth index.\n');
fprintf('Maximum error versus exact curve: %.3g index units.\n',maxError);
% Build validation: MATLAB syntax and an independent numerical reference
% check passed. Actual MATLAB execution still needs verification in your account.
