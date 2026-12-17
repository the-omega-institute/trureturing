using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout;

internal sealed class RationalReadoutGridDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Denominator of a normalized squared-block reading",
        H("Denominator of a normalized squared-block reading"),
        Blocks(Describe.Lean(
            DescribeId.Create("retained-child-rational-grid"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid.gaussian_density_grid"),
            H("Common denominator of the reading"),
            StatementSource.FromAuthor(Disp(new Formula.Relation(
                DefinitionDsl.Id("S"), FormulaRelationOperator.LessThanOrEqual,
                new Formula.Power(DefinitionDsl.Id("d"), Num(2))))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let the trace-one positive joint matrix Y have a positive common Gaussian-integer denominator d, so dY has Gaussian-integer entries. All normalized squared blocks share a positive integer denominator S. It is the sum of squared norms of the entries of dY. The purity of Y is at most one, so S is bounded by the square of d. The statement allows arbitrary finite parent and child labels."))),
            DescribeRole.Theorem))));
}
