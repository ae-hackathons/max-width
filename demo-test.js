const run=require('./models.js'), assert=require('node:assert/strict');
let count=0;
function check(x){
  const expected=Math.max(...x);
  for(const b of [false,true]){
    const y=run(x,b);
    assert.deepEqual([y.first,y.second,y.third,y.fourth].map(v=>v.length),b?[8,4,6,7]:[6,5,7,8]);
    assert([...y.first,...y.second,...y.third,...y.fourth].every(z=>z>=0));
    assert.equal(y.output,expected);
  }
  count++;
}
function grid(x){if(x.length===5)check(x);else for(let k=-4;k<=4;k++)grid(x.concat(k))}
grid([]);
for(let i=-9;i<=9;i++)check(Array(5).fill(i));
let s=17;
for(let j=0;j<10000;j++)check(Array.from({length:5},()=>((s=(s*16807)%2147483647)%2049-1024)/16));
console.log('Both four-hidden-layer networks matched the independent maximum on '+count+' input tuples including ties and all-negative values.');
