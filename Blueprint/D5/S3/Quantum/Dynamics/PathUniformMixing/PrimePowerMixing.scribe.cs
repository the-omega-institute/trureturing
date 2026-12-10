using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PrimePowerMixingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every odd prime-power path modulus of exponent at least two admits a finite positive law with uniform average mixing.",
        H("Uniform average mixing at odd prime-power path moduli"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-prime-power-path-mixing"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.result"),
                H("A finite positive uniform mixing law"),
                StatementSource.FromAuthor(Disp(MixingEquation())), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing")),
                Blocks(
                    Paragraph(Text("Let p be an odd prime and a an integer at least three. Put q = p to the power a, N = q minus one, and m = N/2. For the native path on N vertices, let A be its adjacency matrix and let M(t,u,v) be the squared modulus of the (u,v) entry of exp(i t A). There exist k distinct positive real times and k strictly positive real weights of total mass one, with 1 ≤ k ≤ m squared plus one, satisfying the displayed identity simultaneously for every u and v.")),
                    Paragraph(Text("The finite stretched phase law supplies complex unit coordinates with product one on each nonzero folded residue block. Taken as circle coordinates, these points lie on the folded phase torus. Taking real parts of their weighted pair moments gives stretched difference moments −λ/N above the diagonal, with stretch factor λ > 1, and zero sum moments on and below the diagonal.")),
                    Paragraph(Text("Positive orbit transfer realizes the unscaled difference moments −1/N above the diagonal and the same zero sum moments on and below the diagonal at actual positive times with the stated support bound. Cosine evenness supplies the reversed differences, mass one supplies the repeated-index differences, and symmetry supplies the remaining sums. Since q = N + 1 and N is even, the path-projector identity yields the entrywise average J/N.")),
                    Paragraph(Text("These moduli form an unbounded family outside the powers of two, primes and twice primes in Kang's criterion. This answers the infinite-family question in Section 7 of Viren's paper."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("viren-2026-odd-prime-power-path-mixing"),
                    ResolutionKind.Proved)),
            Describe.Lean(DescribeId.Create("odd-prime-square-path-mixing"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing.prime_square"),
                H("Uniform average mixing at odd prime squares"),
                StatementSource.FromAuthor(Disp(SquareStatement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing")),
                Blocks(
                    Paragraph(Text("The same native mixing matrix M is used on the path with N = p² − 1 vertices. One collection of times and weights works simultaneously for every vertex pair, so its matrix average is J/N.")),
                    Paragraph(Text("The square phase law uses the negatives of a permuted copy of the block phases for the singleton coordinates. The resulting phase law has block product one, zero nonconjugate moments, and conjugate moments −λ/N off the diagonal for λ = 1 + 1/(2p).")),
                    Paragraph(Text("Positive orbit transfer with exponent parameter one gives a positive time law. Real parts of the phase moments supply the upper-triangular difference target and the lower-triangular and diagonal sum target. Cosine evenness and symmetry recover the complementary entries, while mass one supplies the diagonal difference moments. The native path-projector identity gives the displayed average.")),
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

    private static Formula MixingEquation()
    {
        Formula j = F.Id("j");
        Formula time = new Formula.Subscript(F.Id("t"), j);
        Formula weight = new Formula.Subscript(F.Id("w"), j);
        Formula entry = new Formula.Apply(F.Id("M"), [time, F.Id("u"), F.Id("v")]);
        return new Formula.Relation(
            Seq(new Formula.Subscript(F.Sum, Seq(D(1), Sp, Leq, Sp, j, Sp, Leq, Sp, F.Id("k"))),
                Sp, new Formula.Binary(weight, FormulaBinaryOperator.Multiply, entry)),
            FormulaRelationOperator.Equal, new Formula.Fraction(D(1), F.Id("N")));
    }
}
