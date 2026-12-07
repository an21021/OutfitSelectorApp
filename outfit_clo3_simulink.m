function modelFile = outfit_clo3_simulink()
% RUN: outfit_clo3_simulink
% Creates a simple Simulink PSEUDOCODE diagram, not an executable selector.
% Python Survey -> MATLAB Selection -> Python Display; Database supplies data.
% Internal zeros only provide arrow ports. No app/JSON/database is executed.
% No differential equations or feedback-control coursework is demonstrated.
if ~license('test','Simulink') || isempty(ver('simulink'))
    error('Simulink access is required.');
end
load_system('simulink');
name='outfit_process_clean'; number=1;
while bdIsLoaded(name) || isfile([name '.slx'])
    name=sprintf('outfit_process_clean_%d',number); number=number+1;
end
new_system(name);

% Three aligned steps, plus one database below. No paragraphs on the canvas.
box(name,'Python Survey',[70 100 250 175],0,1, ...
    'Ask preferences and occasion; save answers; export the MATLAB request.');
box(name,'MATLAB Selection',[410 100 590 175],2,1, ...
    'Read survey and catalog; categorize, score and combine clothes; export outfit IDs.');
box(name,'Python Display',[750 100 930 175],2,0, ...
    'Import MATLAB IDs; find photos; display and browse outfit combinations.');
box(name,'Database',[70 290 250 365],0,2, ...
    'Clothing catalog goes to MATLAB; product photos go to Python.');

% Short arrow labels keep the diagram readable.
connect(name,'Python Survey/1','MATLAB Selection/1','Answers');
connect(name,'MATLAB Selection/1','Python Display/1','Outfit IDs');
connect(name,'Database/1','MATLAB Selection/2','Catalog');
connect(name,'Database/2','Python Display/2','Photos');

% Detailed explanations are in block descriptions, not surrounding text.
modelFile=[name '.slx'];
save_system(name,modelFile);
open_system(name);
set_param(name,'ZoomFactor','FitSystem');
fprintf('Saved %s. Four boxes show project data flow only; do not simulate.\n',modelFile);
end

function box(model,label,position,inputs,outputs,description)
% Hide technical port labels and show just one process name inside each box.
path=[model '/' label];
add_block('built-in/Subsystem',path,'Position',position);
set_param(path,'Mask','on','MaskDisplay',['disp(''' label ''')'], ...
    'ShowName','off','ShowPortLabels','none','FontSize','13','Description',description);
for p=1:inputs
    suffix=num2str(p); y=40*p;
    add_block('built-in/Inport',[path '/In' suffix],'Port',suffix,'Position',[20 y 45 y+14]);
    add_block('built-in/Terminator',[path '/End' suffix],'Position',[100 y 120 y+14]);
    add_line(path,['In' suffix '/1'],['End' suffix '/1']);
end
for p=1:outputs
    suffix=num2str(p); y=120+40*p;
    add_block('built-in/Constant',[path '/Placeholder' suffix], ...
        'Value','0','Position',[20 y 50 y+20]);
    add_block('built-in/Outport',[path '/Out' suffix],'Port',suffix, ...
        'Position',[100 y 125 y+14]);
    add_line(path,['Placeholder' suffix '/1'],['Out' suffix '/1']);
end
end

function connect(model,source,destination,label)
line=add_line(model,source,destination,'autorouting','on');
set_param(line,'Name',label);
end
