# Lean files with the kernel checks of a box, chained by imports so that they run one at a time.
import sys
sys.path.insert(0, '/root/work/num/range')
from boxgen import OUTROOT
def w(box, name, prev, doc, body):
    src = (f'/-\n{doc}\n-/\nimport LatticeFracture.Range.{box}.{prev}\n\nnamespace LatticeFracture.Range.{box}\n\n'
           f'open LatticeFracture.Cert LatticeFracture.Range\n\n{body}\n\nend LatticeFracture.Range.{box}\n')
    open(OUTROOT + f'{box}/{name}.lean', 'w').write(src)
def certs(box):
    K = 'set_option maxRecDepth 100000 in\n'
    w(box, 'CertQA', 'Defs', f'Kernel check for box `{box}`: the coarse table of the linear period map at the centre of the\nlower line is the rounded fine table.',
      K + 'theorem Q_okA : Q.okA = true := by decide +kernel')
    w(box, 'CertQB', 'CertQA', f'Kernel check for box `{box}`: four squarings of the coarse table, with bounds for the norms of\nthe powers `2^k`, `k ≤ 4`, of the linear period map, and the checkpoint table.',
      K + 'theorem Q_okLo : RCPar.okLo Q Qb L4 e4 = true := by decide +kernel')
    w(box, 'CertQC', 'CertQB', f'Kernel check for box `{box}`: one squaring from the first checkpoint table to the second, with\nthe bound for the norm of the 32nd power of the linear period map.',
      K + 'theorem Q_okS : okS Q.SC L4 e4 L5 e5 (Qb.getD 5 0) = true := by decide +kernel')
    w(box, 'CertQD', 'CertQC', f'Kernel check for box `{box}`: one squaring from the second checkpoint table, with the bound for\nthe norm of the 64th power of the linear period map.',
      K + 'theorem Q_okTop : okTop Q.SC L5 e5 (Qb.getD 6 0) = true := by decide +kernel')
    prev = 'CertQD'
    for ln in 'mp':
        for i in range(4):
            nm = f'CertN{ln}{i}'
            w(box, nm, prev, f'Kernel check for box `{box}`: point certificate at node {i} of the {"lower" if ln == "m" else "upper"} line, with the bounds\nused by the line certificate.',
              K + f'theorem N{ln}{i}_ok : LCert.nodeOK N{ln}{i} L{ln}.m L{ln}.bx L{ln}.br L{ln}.be L{ln}.bs = true := by\n  decide +kernel')
            prev = nm
    w(box, 'CertV', prev, f'Kernel check for box `{box}`: bounds for the coefficients of the cubic interpolants of the node\nvectors on the two lines.',
      K + 'theorem Lm_okV : Lm.okV = true := by decide +kernel\n\n' + K + 'theorem Lp_okV : Lp.okV = true := by decide +kernel')
    prev = 'CertV'
    for i in range(4):
        nm = f'CertS{i}'
        w(box, nm, prev, f'Kernel check for box `{box}`: sign certificate with tightened thresholds at node {i} of the lower\nline.',
          K + f'theorem S{i}_ok : (signCert Nm{i} Bx.sa Bx.sb).okG (tighten Bx.μ rchecks) 249 = true := by\n  decide +kernel')
        prev = nm
    w(box, 'CertB', prev, f'Kernel check for box `{box}`: the rational inequalities that link the certificates.',
      K + 'theorem Bx_okB : Bx.okB = true := by decide +kernel')
if __name__ == '__main__': certs(sys.argv[1])
