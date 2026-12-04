using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows14To19Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows14To19";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_17_0", "Cap 17 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_18_0", "Cap 18 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_18_1", "Cap 18 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_19_0", "Cap 19 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_19_1", "Cap 19 and lower mass 1",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_19_2", "Cap 19 and lower mass 2",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("check_19_3", "Cap 19 and lower mass 3",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("tail_14", "Cap 14 and lower masses from 0",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_15", "Cap 15 and lower masses from 0",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_16", "Cap 16 and lower masses from 0",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_17", "Cap 17 and lower masses from 1",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_18", "Cap 18 and lower masses from 2",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."),
            Claim("tail_19", "Cap 19 and lower masses from 4",
                "The tail checker verifies the remaining lower masses in the factored wrapped check."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
