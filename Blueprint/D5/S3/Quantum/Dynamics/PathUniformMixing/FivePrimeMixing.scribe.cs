using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class FivePrimeMixingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every prime p at least thirteen gives a finite positive uniform mixing law at path modulus 5p.",
        H("Uniform average mixing at five times a prime"),
        Blocks(
            Describe.Lean(DescribeId.Create("five-prime-path-mixing"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeMixing.five_prime"),
                H("Uniform average mixing at five times a prime"),
                StatementSource.FromAuthor(Disp(MixingStatement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing")),
                Blocks(
                    Paragraph(Text("On the path with N = 5p − 1 vertices and native adjacency matrix A, M(t,u,v) is the squared modulus of the (u,v) entry of exp(i t A). The same times and weights work for all vertex pairs, giving the matrix average J/N.")),
                    Paragraph(Text("The phase slots map to the native folded indices through the private row and column pivots and the two-element CRT intersection fibers. This bijection identifies the image of each row or column embedding with the corresponding folded residue block.")),
                    Paragraph(Text("The finite phase law has product one on these blocks, zero sum moments, and off-diagonal conjugate moments −λ/N with λ > 36/31. Every integer vector with zero frequency dot product defines a character that is identically one on the time orbit. Each such vector is an integer linear combination of the row and column incidences, so the block products give character value one on every transported phase sample. This places every sample in the closure of the strictly positive time orbit.")),
                    Paragraph(Text("The shared convex transfer realizes the target moments at distinct positive times. Real parts provide the stored difference and sum moments, cosine symmetry recovers the other entries, and the projector criterion gives uniform mixing.")),
                    Paragraph(Text("This establishes the existence assertion for moduli q = 5p with p prime and p ≥ 13. [Viren’s Conjecture 1.5](https://arxiv.org/html/2612.12347v1#S1.Thmtheorem5)"))),
                DescribeRole.Theorem))));

    private static Formula MixingStatement()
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
        Formula assumptions = Seq(Call("Prime", p), Sp, Land, Sp, Seq(D(1, 3), Sp, Leq, Sp, p),
            Sp, Land, Sp, n, Sp, Eq, Sp, D(5), Sp, Cdot, Sp, p, Sp, Minus, Sp, D(1));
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
