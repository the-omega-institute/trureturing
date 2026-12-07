using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesTwentySixWrappedRows25Part0Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixWrappedRows25Part0";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite cases of the transverse wrapped overlap check.",
        H("Finite cases of the transverse wrapped overlap check"),
        Blocks(
            Claim("check_25_0", "Cap 25 and lower mass 0",
                "The factored wrapped check succeeds for this cap and lower mass."),
            Claim("massZero_Head16To16", "Mass-zero leading occupancies 16",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head17To18", "Mass-zero leading occupancies 17 through 18",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head19To21", "Mass-zero leading occupancies 19 through 21",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head22To23", "Mass-zero leading occupancies 22 through 23",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head24To24", "Mass-zero leading occupancies 24",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head25To25", "Mass-zero leading occupancies 25",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head26To26", "Mass-zero leading occupancies 26",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head27To27", "Mass-zero leading occupancies 27",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head28To28", "Mass-zero leading occupancies 28",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head29To29", "Mass-zero leading occupancies 29",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head30To31", "Mass-zero leading occupancies 30 through 31",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head32To34", "Mass-zero leading occupancies 32 through 34",
                "The head range passes the cap-25 wrapped check at lower mass zero."),
            Claim("massZero_Head35To40", "Mass-zero leading occupancies 35 through 40",
                "The head range passes the cap-25 wrapped check at lower mass zero."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string paragraph) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-low-residues-distance26-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(paragraph))), DescribeRole.Theorem);
}
