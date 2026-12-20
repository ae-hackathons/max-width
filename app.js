const by=id=>document.getElementById(id);
const add=(tag,txt,cls,host)=>{const z=document.createElement(tag); z.textContent=txt; z.className=cls; host.append(z); return z};
function explain(btn,a,m,msg){
  document.querySelectorAll('#grid button').forEach(z=>z.setAttribute('aria-pressed',String(z===btn)));
  by('why').textContent='('+a+', '+m+')   '+msg;
}
let initial;
for(let m=6;m>=3;m--){
  add('span',m,'tick',by('grid'));
  for(let a=5;a<=9;a++){
    const no=a<6||a===6&&m<5, yes=a>=6&&m>=5||a>=8&&m>=4;
    const msg=a<6?'The first layer needs at least six neurons.':no?'Six in the first layer force at least five in the second.':yes?(m>=5?'The reference construction fits. Extra neurons can stay at zero.':'The pair construction stores three shifted winners and one shift.'):'Our bounds leave this pair undecided.';
    const btn=add('button',no?'×':yes?'✓':'?', no?'no':yes?'yes':'maybe',by('grid'));
    btn.setAttribute('aria-label',a+' in the first, '+m+' in the second. '+msg);
    btn.onclick=()=>explain(btn,a,m,msg);
    if(a===6&&m===4)initial=btn;
  }
}
add('span','','',by('grid'));
for(let a=5;a<=9;a++)add('span',a,'tick',by('grid'));
initial.click();
const range=Array.from('ABCDE',name=>{
  const l=add('label',name,'',by('inputs')),field=add('input','','',l);
  Object.assign(field,{type:'range',min:'-9',max:'9',step:'1',value:'0',oninput:render});
  add('output','','',l);return field;
});
function render(){
  const x=range.map(s=>+s.value),v=Math.max(...x);
  range.forEach(s=>{s.nextElementSibling.textContent=s.value;s.parentElement.classList.toggle('winner',+s.value===v)});
  by('truth').textContent='Largest input   '+v;
  by('models').replaceChildren();
  for(const pair of [false,true]){
    const y=runMax(x,pair),card=add('article','','',by('models'));
    add('h3',pair?'8 then 4 neurons':'6 then 5 neurons','',card);
    add('p',pair?'Compare A with B, C with D and keep E. Shift all three winners up together.':'Use E as the reference. Keep each positive difference from E and both signs of E.','',card);
    [y.first,y.second,y.third,y.fourth].forEach((row,i)=>{
      const line=add('div','','layer',card);
      add('strong','Layer '+(i+1),'',line);
      for (const z of row)add('span',z,z?'lit':'',line);
    });
    add('div','Output   '+y.output,'answer',card);
  }
}
for (const b of document.querySelectorAll('[data-x]'))b.onclick=()=>{b.dataset.x.split(',').forEach((z,i)=>range[i].value=z);render()};
document.querySelector('[data-x]').click();
