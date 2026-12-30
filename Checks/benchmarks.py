"""Reproduce the numerical comparison in Table 1 and Figure 1.

Only the reference column and the error at the reference value use these
numerical estimates. Quoted uncertainties are transcribed, not inferred.
See Benchmarks.md. No estimates enter dimensions.py or the Lean proofs.
"""
from fractions import Fraction as F
from pathlib import Path
from math import ceil

if not __debug__:
    raise RuntimeError("Enable assertions for the verification")

# d: (central value, uncertainty on final digits, citation key)
references = {
    3: ('0.221654628', 2, 'FXL'),
    4: ('0.149693785', 10, 'LM4'),
    5: ('0.11391498', 2, 'LM56'),
    6: ('0.0922982', 3, 'LM56'),
    7: ('0.07770891', 4, 'Xiao'),
    8: ('0.067155', 1, 'BP'),
    9: ('0.059148', 1, 'BP'),
}

def comparison():
    """Dimension, bounds in millionths, T, reference, error and cap in bp."""
    lines = Path(__file__).with_name('dimensions.txt').read_text().splitlines()
    for line in lines:
        if not line or not line[0].isdigit():
            continue
        d, low, high, first, third = map(int,line.split())
        if d not in references:
            continue
        central, unc, cite = references[d]
        ref = F(central)
        t = F(1,2*d)
        T = t + t*t + F(7,3)*t**3
        assert F(low,10**6) < ref < F(high,10**6)
        assert T < ref
        assert ceil(10000*(1-T*10**6/high)) == third
        assert ceil(10000*(1-t*10**6/high)) == first
        obs = round(10000*(1-T/ref))
        assert obs <= third
        yield d, low, high, T, central, unc, cite, obs, third

if __name__ == '__main__':
    data = list(comparison())
    assert [row[0] for row in data] == list(range(3,10))
    print("d  L*10^6 H*10^6 T*10^6(rounded) reference citation  estimated_error_bp  upper_bound_bp")
    for d,lo,hi,T,v,unc,ref,obs,cap in data:
        print(d,lo,hi,round(10**6*T),f'{v}({unc})',ref,obs,cap)
    # Independent d=8 comparison, reciprocal of Berche et al. Table 2
    k = 1/F('14.8933')
    assert round(k*10**6) == 67144
    assert round(10**6*F('0.0008')*k*k) == 4
    print("d=8 alternative from Berche et al., central value rounded to millionths",round(k*10**6))
