using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows20To21Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows20To21";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_20_0", "Cap 20 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_20_1", "Cap 20 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_20_2", "Cap 20 and lower mass 2",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_20_3", "Cap 20 and lower mass 3",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_0", "Cap 21 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_1", "Cap 21 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_2", "Cap 21 and lower mass 2",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_3", "Cap 21 and lower mass 3",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_4", "Cap 21 and lower mass 4",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_21_5", "Cap 21 and lower mass 5",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_20", "Cap 20 and lower masses from 4",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_21", "Cap 21 and lower masses from 6",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
