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
                new Formula.Fraction(Num(2), Multiply(Num(5), new Formula.Power(DefinitionDsl.Id("D"), Num(2)))),
                FormulaRelationOperator.LessThanOrEqual,
                Call("totalVariation", DefinitionDsl.Id("p"), Call("densityReading", DefinitionDsl.Id("Y")))))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The target p is parameterTable at zero. The positive trace-one joint matrix Y has one child level and a positive Gaussian-rational common denominator at most D. Trace one supplies a nonzero diagonal cell. For a different label of the same sign, the target off-diagonal probability is one third of the target diagonal probability. Reduction modulo three and descent exclude that ratio in the Gaussian-rational reading. The difference between three times the off-diagonal reading and the diagonal reading has magnitude at least 1/D². The off-diagonal entry occurs twice by symmetry, so equal masses bound the same difference by five halves times total variation. " +
                "[Book derivation](https://github.com/the-omega-institute/trureturing/pull/42224)"))),
            DescribeRole.Theorem))));
}
