using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows25Part3Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Part3";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_25_4", "Cap 25 and lower mass 4",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_5", "Cap 25 and lower mass 5",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_6", "Cap 25 and lower mass 6",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_7", "Cap 25 and lower mass 7",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_8", "Cap 25 and lower mass 8",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_9", "Cap 25 and lower mass 9",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_10", "Cap 25 and lower mass 10",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_11", "Cap 25 and lower mass 11",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_12", "Cap 25 and lower mass 12",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_13", "Cap 25 and lower mass 13",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_14", "Cap 25 and lower mass 14",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_15", "Cap 25 and lower mass 15",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_16", "Cap 25 and lower mass 16",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_25_17", "Cap 25 and lower mass 17",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_25", "Cap 25 and lower masses from 18",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
