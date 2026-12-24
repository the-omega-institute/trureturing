using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class DetectorCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/DetectorCompression.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Stabilization of powers characterizes exact recovery from repeated detector covers.",
        H("When repeated detector hits certify product recovery"),
        Blocks(
            Describe.Lean(DescribeId.Create("hits"), DeclarationHandle.Create(Owner + "hits"),
                H("How often a probe changes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a probe in a finite monoid. Count the positions in the list whose letter changes that probe under right multiplication. Each position is tested against the original probe. Equal letters in different positions count separately."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Aperiodicity and exact compression"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep a list of pairwise commuting factors. For each omitted letter, every probe that it changes must have at least the monoid size minus one hits among the kept positions. Dropping such a suffix always preserves the product exactly when all powers stabilize at a common exponent.")),
                    Paragraph(Text("Use the retained product as probe. Each hit strictly decreases the principal right ideal of the running product. If a dropped letter still changed the final product, the last ideal would contain at least two elements. This leaves too few strict decreases for the required count. Conversely, keep one less than the monoid size in copies of a single letter and drop one more copy. The compression law forces two consecutive powers to coincide."))),
                DescribeRole.Theorem))));
}
