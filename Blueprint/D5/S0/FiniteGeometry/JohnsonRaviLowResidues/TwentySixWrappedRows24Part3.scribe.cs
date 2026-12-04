using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows24Part3Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows24Part3";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_24_4", "Cap 24 and lower mass 4",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_5", "Cap 24 and lower mass 5",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_6", "Cap 24 and lower mass 6",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_7", "Cap 24 and lower mass 7",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_8", "Cap 24 and lower mass 8",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_9", "Cap 24 and lower mass 9",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_10", "Cap 24 and lower mass 10",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_11", "Cap 24 and lower mass 11",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_12", "Cap 24 and lower mass 12",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_24_13", "Cap 24 and lower mass 13",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_24", "Cap 24 and lower masses from 14",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
