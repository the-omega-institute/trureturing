using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.BanachGeometry;

internal sealed class FiniteCircularSharpRootDocument : IScribeDocumentDefinition
{
    private const string Result =
        "D5/S3/Analytic/BanachGeometry/FiniteCircularSharpRoot.norm_root_subset_sum_le";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/lizhaoli2026circularjordan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A consecutive block maximizes the modulus of a root sum at fixed cardinality.",
        H("Sharp bound on subset sums of roots of unity"),
        Blocks(Describe.Lean(
            DescribeId.Create("sharp-root-subset-bound"), DeclarationHandle.Create(Result),
            H("Projection onto the argument of the sum"),
            StatementSource.FromAuthor(Disp(Seq(
                new Formula.Norm(Seq(new Formula.Subscript(Sum, Seq(F.Id("k"), Sp, InMacro, Sp, F.Id("A"))),
                    Sp, new Formula.Power(Omega, F.Id("k")))), Sp, Leq, Sp,
                new Formula.Fraction(
                    Seq(Sin, Open, new Formula.Absolute(F.Id("A")), Alpha, Close),
                    Seq(Sin, Alpha))))),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text("Let m ≥ 2, α = π/m, ω = exp(2πi/m) and A be any subset of the indices 0 through m − 1. For s = |A|, round the ideal starting index of the arc centered on the argument of the sum to obtain a consecutive cyclic block of size s. Its projections onto that direction are at least cos(sα), while the complementary projections are at most cos(sα). The exchanged sets have equal size. The resulting projected bound is at most the modulus of the block sum, which is the sine profile. The inequality includes the empty and full subsets."))),
            DescribeRole.Theorem)),
        []));
}
