/* Real network calculations for the five-input case. No trained parameters. */
function runMax(xs, pairFirst) {
  const relu = v => v > 0 ? v : 0;
  const [a,b,c,d,r] = xs;
  let first, second, candidates;
  if (pairFirst) {
    const left = [a,c,r], right = [b,d];
    first = [...left,...left.map(x=>-x),...right.map((x,i)=>x-left[i])].map(relu);
    const shift = first[3]+first[4]+first[5];
    second = [...left.map((_,i)=>first[i]-first[i+3]+(i===2?0:first[i+6])+shift),shift].map(relu);
    candidates = [0,1,2,2].map(i=>second[i]-second[3]);
  } else {
    first = [a-r,b-r,c-r,d-r,r,-r].map(relu);
    second = [...first.slice(0,4).map(x=>x+first[4]),first[5]].map(relu);
    candidates = [0,1,2,3].map(i=>second[i]-second[4]);
  }
  // Candidates are affine forms. Layers 3 and 4 copy nonnegative channels.
  const [u,v,w,z]=candidates;
  const third = [...second,v-u,z-w].map(relu);
  const j=second.length;
  const fourth = [...third,w+third[j+1]-u-third[j]].map(relu);
  const output=(fourth[0]-fourth[j-1])+fourth[j]+fourth[j+2];
  return {first,second,third,fourth,candidates,output};
}
if (typeof module !== 'undefined') module.exports = runMax;
