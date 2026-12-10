using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class PrimePowerMixingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every odd prime-power path modulus of exponent at least three admits a finite positive law with uniform average mixing.",
        H("Uniform average mixing at odd prime-power path moduli"),
        Blocks(Describe.Lean(DescribeId.Create("odd-prime-power-path-mixing"),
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
                ResolutionKind.Proved)))));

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
