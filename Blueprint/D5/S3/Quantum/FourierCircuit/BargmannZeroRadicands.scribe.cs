using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class BargmannZeroRadicandsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical Bargmann transport survives zero imaginary radicals",
        H("Physical Bargmann transport survives zero imaginary radicals"), Blocks(
            Describe.Lean(DescribeId.Create("bargmann-zero-born-positivity"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.born_positive"),
                H("Cyclic physical closure forces each Born entry positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With normalized physical overlaps, a vanishing overlap forces a second one to vanish and contradicts the sum of squared norms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bargmann-zero-radical-transport"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.transport_factor_nonzero"),
                H("The full transport factors never vanish"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An imaginary part can be zero without invalidating cancellation of the full complex factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bargmann-zero-radical-singleton"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/BargmannZeroRadicands.singleton_flip_impossible"),
                H("Singleton flips remain impossible with real unflipped factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero radicands are fixed, so the written common-C3 Galois proof extends its rank and support obstruction to degenerate Heron and sector determinant inputs. Proper multipartite supports are not ruled out."))), DescribeRole.Theorem))));
}
