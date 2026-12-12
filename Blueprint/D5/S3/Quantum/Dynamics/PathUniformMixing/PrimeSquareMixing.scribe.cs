using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PrimeSquareMixingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every odd prime-square path modulus admits a finite positive law with uniform average mixing.",
        H("Uniform average mixing at odd prime squares"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-prime-square-path-mixing"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/PrimeSquareMixing.prime_square"),
                H("Uniform average mixing at odd prime squares"),
                StatementSource.FromAuthor(Disp(SquareStatement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing")),
                Blocks(
                    Paragraph(Text("On the path with N = p² − 1 vertices and adjacency matrix A, M(t,u,v) is the squared modulus of the (u,v) entry of exp(i t A). One collection of times and weights works simultaneously for every vertex pair, so its matrix average is J/N.")),
                    Paragraph(Text("The square phase law uses the negatives of a permuted copy of the block phases for the singleton coordinates. The resulting phase law has block product one, zero nonconjugate moments, and conjugate moments −λ/N off the diagonal for λ = 1 + 1/(2p).")),
                    Paragraph(Text("The block products put the unit-circle phase samples in the folded phase torus for q = p² and block modulus p. The closure theorem at exponent parameter e = 1 identifies this torus with the closure of the strictly positive time orbit. The shared positive-time transfer then uses that closure membership and the stretched phase moments to obtain the law. Real parts of the phase moments supply the upper-triangular difference target and the lower-triangular and diagonal sum target. Cosine evenness and symmetry recover the complementary entries, while mass one supplies the diagonal difference moments. The native path-projector identity gives the displayed average.")),
                    Paragraph(Text("This establishes the existence assertion in Viren’s Conjecture 1.5 for moduli q = p² with p an odd prime."))),
                DescribeRole.Theorem))));

    private static Formula SquareStatement()
    {
        Formula p = F.Id("p"), n = F.Id("N"), k = F.Id("k"), j = F.Id("j");
        Formula t = F.Id("t"), w = F.Id("w"), u = F.Id("u"), v = F.Id("v");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula support = Call("Fin", k);
        Formula vertices = Call("Fin", n);
        Formula time = Call("t", j);
        Formula weight = Call("w", j);
        Formula entry = Call("M", time, u, v);
        Formula total = new Formula.Subscript(Sum, Seq(j, Sp, InMacro, Sp, support));
        Formula half = new Formula.Fraction(n, D(2));
        Formula bound = Seq(D(1), Sp, Leq, Sp, k, Sp, Leq, Sp,
            new Formula.Power(Parenthesized(half), D(2)), Sp, Plus, Sp, D(1));
        Formula positive = Quantified(Forall, j, support,
            Parenthesized(Seq(D(0), Sp, Lt, Sp, time, Sp, Land, Sp, D(0), Sp, Lt, Sp, weight)));
        Formula mass = Seq(total, Sp, weight, Sp, Eq, Sp, D(1));
        Formula average = Quantified(Forall, Seq(u, Comma, Sp, v), vertices,
            Seq(total, Sp, weight, Sp, Cdot, Sp, entry, Sp, Eq, Sp, new Formula.Fraction(D(1), n)));
        Formula law = Seq(bound, Sp, Land, Sp, Call("Injective", t), Sp, Land, Sp, Parenthesized(positive),
            Sp, Land, Sp, mass, Sp, Land, Sp, Parenthesized(average));
        Formula assumptions = Seq(Call("Prime", p), Sp, Land, Sp, Call("Odd", p),
            Sp, Land, Sp, n, Sp, Eq, Sp, new Formula.Power(p, D(2)), Sp, Minus, Sp, D(1));
        return Quantified(Forall, Seq(p, Comma, Sp, n), naturals,
            Seq(Parenthesized(assumptions), Sp, Rightarrow, Sp,
                Quantified(Exists, k, naturals, Quantified(Exists, Seq(t, Comma, Sp, w),
                    new Formula.Power(reals, support), Parenthesized(law)))));
    }

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Quantified(Formula quantifier, Formula indices, Formula domain, Formula body) =>
        Seq(quantifier, Sp, indices, Sp, InMacro, Sp, domain, Comma, Sp, body);
}
