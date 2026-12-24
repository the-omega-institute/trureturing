using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class HigherPowerStretchedPhaseLawDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Dynamics/PathUniformMixing/HigherPowerStretchedPhaseLaw.finite_stretched_phase_law";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite law on the block product-one subgroup has an exact stretched negative conjugate moment.",
        H("Stretched phase moments at powers of odd integers"),
        Blocks(
            Paragraph(Text("Let p and e be natural numbers with 1 < p, p odd, and e ≥ 2. Put h = p^e, q = p^(e+1), b = floor(h/2), s = floor(p/2), n = b + s, and m = floor(q/2) = pb + s. The phase coordinates run over I = {1, …, m}. For 1 ≤ r ≤ b, let B(r) be the set of coordinates whose residues modulo h are r or −r. Each B(r) has size p. The other s coordinates are singletons.")),
            Paragraph(Text("Put L = 2m/(pn + 2s), λ = (1 + L)/2, x = (1 − λs/m)/p, and α = λn/(2mx).")),
            Describe.Lean(DescribeId.Create("finite-stretched-phase-law"), DeclarationHandle.Create(Gid),
                H("Finite law on the block product-one subgroup"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here k is a natural number, A = Fin(k) indexes the atoms, w(a) is real, and z(a,i) is complex. The identity 2m − (pn + 2s) = p(b − s) gives L > 1. Since 1 < λ < L, the budget λ(pn + 2s) < 2m implies 0 < λn < 2mx. This gives x > 0 and 0 < α < 1. The numerator of x is less than one, so x < 1.")),
                    Paragraph(Text("With probability x choose one root per group and copy it to every member. Within this branch use independent uniform p-th roots with probability 1 − α, and a uniform permutation of a labelled multiset with probability α. Since n is congruent to p − 1 modulo p, the multiset consists of complete copies of the p roots and one extra copy with the root 1 removed. Its sum is −1.")),
                    Paragraph(Text("With probability 1 − x, independently permute the full set of roots in each size-p block and choose the singleton roots independently. The complete product of the roots is one for odd p. In the grouped branch the product on a block is the p-th power of its common root, also one.")),
                    Paragraph(Text("In a uniform permutation of M labelled unit values with sum S, every ordered pair of distinct positions has the same conjugate moment. Summing over all such positions gives |S|² − M, which is divided by M(M − 1). The within-block moment from a complete permutation is −1/(p − 1), and the across-group moment from the multiset permutation is −1/n. The mixture gives x + (1 − x)(−1/(p − 1)) for the former case and xα(−1/n) for the latter. Both equal −λ/(2m).")),
                    Paragraph(Text("Multiply every phase in an atom by a shared independent uniform p-th root. This preserves the block products and the conjugate moments. The nonconjugate moments acquire the mean square of the rotation, which is zero because squaring permutes the roots for odd p."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(V(name), [.. args]);
    private static Formula All(Formula domain, Formula body, params Formula[] indices) =>
        Seq(Open, Forall, Sp, Joined(indices), Sp, InMacro, Sp, domain, Comma, Sp, body, Close);
    private static Formula Joined(Formula[] indices) =>
        Seq(indices.SelectMany((index, i) => i == 0 ? new[] { index } : new[] { Comma, Sp, index }).ToArray());
    private static Formula Product(Formula index, Formula domain, Formula value) =>
        Seq(new Formula.Subscript(Prod, Seq(index, Sp, InMacro, Sp, domain)), Sp, value);
    private static Formula Total(Formula index, Formula domain, Formula value) =>
        Seq(new Formula.Subscript(Sum, Seq(index, Sp, InMacro, Sp, domain)), Sp, value);
    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);
    private static Formula And(Formula first, Formula second) => Seq(first, Sp, Land, Sp, second);
    private static Formula Times(Formula left, Formula right) => Seq(left, Sp, Cdot, Sp, right);

    private static Formula Statement()
    {
        Formula a = V("a"), i = V("i"), j = V("j"), r = V("r");
        Formula atoms = V("A"), indices = V("I");
        Formula weight = Call("w", a), zi = Call("z", a, i), zj = Call("z", a, j);
        Formula stretch = Seq(D(1), Sp, Lt, Sp, V("L"), Sp, Land, Sp, D(1), Sp, Lt, Sp, LambdaLower);
        Formula probabilities = Seq(D(0), Sp, Lt, Sp, V("x"), Sp, Lt, Sp, D(1), Sp, Land, Sp,
            D(0), Sp, Lt, Sp, Alpha, Sp, Lt, Sp, D(1));
        Formula normalization = And(All(atoms, Seq(D(0), Sp, Leq, Sp, weight), a),
            Equal(Total(a, atoms, weight), D(1)));
        Formula support = And(All(atoms, All(indices, Equal(new Formula.Absolute(zi), D(1)), i), a),
            All(atoms, Seq(Forall, Sp, r, Comma, Sp, D(1), Sp, Leq, Sp, r, Sp, Leq, Sp, V("b"),
                Sp, Rightarrow, Sp, Equal(Product(i, Call("B", r), zi), D(1))), a));
        Formula conjugate = All(indices, Seq(i, Sp, Neq, Sp, j, Sp, Rightarrow, Sp,
            Equal(Total(a, atoms, Times(weight, Times(zi, Seq(Overline, Grp(zj))))),
                Seq(Minus, new Formula.Fraction(LambdaLower, Times(D(2), V("m")))))), i, j);
        Formula nonconjugate = All(indices, Equal(Total(a, atoms, Times(weight, Times(zi, zj))), D(0)), i, j);
        return And(And(stretch, probabilities),
            Seq(Exists, Sp, V("k"), Comma, Sp, V("w"), Comma, Sp, V("z"), Comma, Sp,
                Grp(And(normalization, And(support, And(conjugate, nonconjugate))))));
    }
}
