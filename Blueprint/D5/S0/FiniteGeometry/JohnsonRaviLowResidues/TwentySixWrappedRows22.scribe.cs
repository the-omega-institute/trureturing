using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows22Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows22";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_22_0", "Cap 22 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_1", "Cap 22 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_2", "Cap 22 and lower mass 2",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_3", "Cap 22 and lower mass 3",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_4", "Cap 22 and lower mass 4",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_5", "Cap 22 and lower mass 5",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_6", "Cap 22 and lower mass 6",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_22_7", "Cap 22 and lower mass 7",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_22", "Cap 22 and lower masses from 8",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
