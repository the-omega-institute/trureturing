using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedZeroReplayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedZeroReplay";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Wrapped checks at cap 25 and lower mass zero.",
        H("Wrapped checks at cap 25 and lower mass zero"),
        Blocks(
            Claim("factoredCheck_massZero", "Coverage from the mass-zero head checks",
                "If every leading-occupancy index passes the mass-zero row checker, then the factored wrapped check passes at cap 25 and lower mass zero."),
            Claim("massZero_smallHeads", "The first fifteen head indices",
                "The mass-zero checker succeeds on indices 0 through 14, corresponding to leading occupancies 1 through 15."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
