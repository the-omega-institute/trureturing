using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCertificate";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The wrapped overlap inequality.",
        H("The wrapped overlap inequality"),
        Blocks(
            Claim("wrapped_transverse_numeric26", "The charged partition overlap bound",
                "Let a and b be descending lists of positive occupancies at most 40. Assume 14 ≤ c ≤ 25, sum(a) = 55 + sum(b), total charge at most 4c, and joint top-three spread at most 25. For h ≥ 4, k ≥ 1 and h + k ≥ 28, the overlap bound formed from the horizontal cap, the transverse shift and pair caps, and the total pair cap is at most (sum(a) + sum(b) − 26)(h + k) + 676."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
