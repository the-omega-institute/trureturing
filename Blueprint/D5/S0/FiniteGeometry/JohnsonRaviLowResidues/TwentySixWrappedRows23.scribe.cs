using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows23Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows23";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_23_0", "Cap 23 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_1", "Cap 23 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_2", "Cap 23 and lower mass 2",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_3", "Cap 23 and lower mass 3",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_4", "Cap 23 and lower mass 4",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_5", "Cap 23 and lower mass 5",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_6", "Cap 23 and lower mass 6",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_7", "Cap 23 and lower mass 7",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_8", "Cap 23 and lower mass 8",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_23_9", "Cap 23 and lower mass 9",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_23", "Cap 23 and lower masses from 10",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
