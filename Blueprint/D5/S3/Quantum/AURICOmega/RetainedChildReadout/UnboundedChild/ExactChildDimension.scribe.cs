using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild;

internal sealed class ExactChildDimensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact retained child dimension of the rational table",
        H("Exact retained child dimension of the rational table"),
        Blocks(Describe.Lean(
            DescribeId.Create("unbounded-child-exact-rank"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/ExactChildDimension.exact_child_dimension"),
            H("Exact retained child dimension of the rational table"),
            StatementSource.FromAuthor(Disp(new Formula.Logic(Call("attainableWithChildLevels", Call("p", DefinitionDsl.Id("k")), DefinitionDsl.Id("h")),
                    FormulaLogicOperator.Iff,
                    new Formula.Relation(Add(DefinitionDsl.Id("k"), Num(1)), FormulaRelationOperator.LessThanOrEqual, DefinitionDsl.Id("h"))))),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Here k and h are natural numbers. The table p(k) is the real cast of rationalTable k. The four-projection family follows Corollary 7.1 of Mančinska, Prakash and Schafhauser. The symmetric projection family attains the rank bound. Orthogonality within each pair recovers complementary projections on the common support in any Gram factorization. " +
                "[Retained-child derivation](https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7427339256) · [Four-projection construction](https://arxiv.org/html/2103.01729#S7)"))),
            DescribeRole.Theorem))));
}
