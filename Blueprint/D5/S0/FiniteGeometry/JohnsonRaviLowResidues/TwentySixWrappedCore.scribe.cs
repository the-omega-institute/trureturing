using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedCoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedCore";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The wrapped partition checker.",
        H("The wrapped partition checker"),
        Blocks(
            Claim("wrappedCases_complete", "Coverage of eligible pairs",
                "For caps from 14 through 25 the generator lists exactly the descending positive occupancy pairs with entries at most 40, mass difference 55, total charge at most 4c and joint top-three spread at most 25. The generator uses the shared cost-parameterized partition enumeration."),
            Claim("affineCheck_sound", "Soundness of the affine check",
                "The affine check supplies the breakpoint inequalities that the wrapped overlap proof uses with offset 676."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
