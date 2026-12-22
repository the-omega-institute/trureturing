using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions.ElizaldeDeutsch;

internal sealed class FormulaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/elizaldedeutsch2021asymmetry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Generating-function coefficients for unimodal compositions.",
        H("Generating-function coefficients for unimodal compositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("coefficient-identity"),
                DeclarationHandle.Create(Owner + "card_unimodalFiber_formula"),
                H("Bivariate coefficient identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For total size n and degree k, the coefficient counts nonempty lists of positive parts that rise weakly to a peak and fall weakly afterward. The degree counts unequal mirrored pairs once.")),
                    Paragraph(Text("Let P(a,b) enumerate the positive coordinatewise nondecreasing pair chains bounded by a and b. Let M(a,b) enumerate weakly increasing positive lists in [a,b]. Both series use z for size and t for asymmetry, with pair degree one for unequal coordinates.")),
                    Paragraph(Text("The coefficient formula is the coefficient of t^k z^n in the sum over a ≥ 1 of (z^a + z^(2a)) P(a,a), plus twice the sum over 1 ≤ a < b of t z^(a+b) P(a,b) M(a,b−1). The first two terms count singleton and equal-pair residuals. Reversal gives the factor two for distinct endpoints. Each sum is finite at fixed n and k."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("elizalde-deutsch-2021-unimodal-asymmetry"),
                    ResolutionKind.Proved)))));
}
