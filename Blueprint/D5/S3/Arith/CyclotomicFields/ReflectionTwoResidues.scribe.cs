using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ReflectionTwoResiduesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite golden and wild row criterion.",
        H("Finite golden and wild row criterion"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-row-criterion"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/ReflectionTwoResidues.twoRowCriterion"),
                H("A golden unit target lies in the wild kernel exactly under a finite test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a field, fix a finite set s of columns i with rows gold(i), wild(i), the sums of c(i)gold(i) and c(i)wild(i) attain 1 and 0 simultaneously exactly when a single column has zero wild coordinate and nonzero gold coordinate, or a two-column determinant gold(i)wild(j)−gold(j)wild(i) is nonzero. The proof constructs the coefficients from one column or a pair. For a complete global unit test, the descended rows and their arithmetic readings must be identified and the selected columns must span the relevant image. Failure of a finite column list excludes its span."))), DescribeRole.Theorem))));
}
