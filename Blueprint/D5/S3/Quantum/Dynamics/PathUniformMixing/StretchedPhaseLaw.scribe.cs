using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class StretchedPhaseLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite law on the block product-one subgroup has an exact stretched negative conjugate moment.",
        H("Stretched phase moments at odd squares"),
        Blocks(
            Paragraph(Text("Take an odd integer p > 1, put q = p², b = floor(p/2), and set λ = 1 + 1/(2p). Take I = {1, …, floor(q/2)} and let B(r) consist of the indices whose residues modulo p are r or −r. There are b blocks of size p and b singleton coordinates.")),
            Describe.Lean(DescribeId.Create("finite-square-stretched-phase-law"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw.finite_square_stretched_phase_law"),
                H("Strict finite phase law at odd squares"),
                StatementSource.FromAuthor(Disp(And(Seq(D(1), Sp, Lt, Sp, LambdaLower),
                    LawStatement(Seq(new Formula.Power(V("p"), D(2)), Sp, Minus, Sp, D(1)))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here k is a natural number, A = Fin(k) indexes the atoms, w(a) is real, and z(a,i) is complex. In the correlated grouped law, choose a word of b roots and independently permute it on the blocks and the singletons, multiplying the singleton copy by −1. For b > 1, mix the all-one word and the word with exponents 0, 2, …, 2b − 2 so the expected squared norm of the sum is b²/(2b − 1). The geometric sum gives norm at most one for the spaced word with ζ = exp(2πi/p), while the all-one word has squared norm b².")),
                    Paragraph(Text("For a word with sum S, a distinct pair on the same side has conjugate moment (|S|² − b)/(b(b − 1)), and a pair across the two sides has conjugate moment −|S|²/b² by independence. At the target squared norm both formulas give −1/(p − 2). For p = 3 the two groups have opposite unit phases, giving moment −1 directly.")),
                    Paragraph(Text("Mix the correlated grouped law with independent uniform group roots, with conditional probability α = λp(p − 2)/((p − 1)(p + 1 − λ)) for the correlated law. Take the entire grouped branch with probability x = (1 − λ/(p + 1))/p, and use the independent full-root permutation branch with probability 1 − x. The probabilities α and x lie strictly between zero and one. The within-block moment is x − (1 − x)/(p − 1) and the distinct-group moment is −xα/(p − 2). Both are −λ/(p² − 1).")),
                    Paragraph(Text("The constant roots on the blocks and the full-root permutations both have block product one. All coordinates have unit modulus, including the signed singleton values. A common independent uniform p-th root rotation preserves the block products and conjugate moments. Its mean square is zero, so all nonconjugate moments vanish."))),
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

    private static Formula LawStatement(Formula denominator)
    {
        Formula a = V("a"), i = V("i"), j = V("j"), r = V("r");
        Formula atoms = V("A"), indices = V("I");
        Formula weight = Call("w", a), zi = Call("z", a, i), zj = Call("z", a, j);
        Formula normalization = And(All(atoms, Seq(D(0), Sp, Leq, Sp, weight), a),
            Equal(Total(a, atoms, weight), D(1)));
        Formula support = And(All(atoms, All(indices, Equal(new Formula.Absolute(zi), D(1)), i), a),
            All(atoms, Seq(Forall, Sp, r, Comma, Sp, D(1), Sp, Leq, Sp, r, Sp, Leq, Sp, V("b"),
                Sp, Rightarrow, Sp, Equal(Product(i, Call("B", r), zi), D(1))), a));
        Formula conjugate = All(indices, Seq(i, Sp, Neq, Sp, j, Sp, Rightarrow, Sp,
            Equal(Total(a, atoms, Times(weight, Times(zi, Seq(Overline, Grp(zj))))),
                Seq(Minus, new Formula.Fraction(LambdaLower, denominator)))), i, j);
        Formula nonconjugate = All(indices, Equal(Total(a, atoms, Times(weight, Times(zi, zj))), D(0)), i, j);
        return Seq(Exists, Sp, V("k"), Comma, Sp, V("w"), Comma, Sp, V("z"), Comma, Sp,
            Grp(And(normalization, And(support, And(conjugate, nonconjugate)))));
    }
}
