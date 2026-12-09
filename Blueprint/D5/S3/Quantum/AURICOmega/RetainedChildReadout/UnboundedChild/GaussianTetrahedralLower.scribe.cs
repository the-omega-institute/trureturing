using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class GaussianTetrahedralLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Gaussian-rational lower bound for the tetrahedral reading",
        H("Gaussian-rational lower bound for the tetrahedral reading"),
        Blocks(Describe.Lean(
            DescribeId.Create("tetrahedral-gaussian-rational-lower"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/GaussianTetrahedralLower.gaussian_density_error_lower"),
            H("Total variation lower bound with one child level"),
            StatementSource.FromAuthor(Disp(new Formula.Relation(
                new Formula.Fraction(Num(1), Multiply(Num(96), new Formula.Power(DefinitionDsl.Id("D"), Num(2)))),
                FormulaRelationOperator.LessThanOrEqual,
                Call("totalVariation", DefinitionDsl.Id("p"), Call("densityReading", DefinitionDsl.Id("Y")))))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The target p is parameterTable at zero. The positive trace-one joint matrix Y has one child level and a positive Gaussian-rational common denominator at most D. The ratio between two prescribed cells would force a nonzero integer square to equal three times a sum of two integer squares. Reduction modulo three and descent exclude that equality. The target's entries lie on the 1/96 grid. The squared-block denominator bound and the equal total masses then give the total variation estimate. " +
                "[Book derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428207293)"))),
            DescribeRole.Theorem))));
}
