using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class DeepMarkedBoundaryModelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal abstract deep marked boundary class model",
        H("Exact finite marked boundary rank obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("actual-deep-boundary-countermodel"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/DeepMarkedBoundaryModel.actual_deep_boundary_countermodel"),
                H("Actual abstract cyclic norm and reflection model at the first deep boundary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal upper additive group has coordinates modulo 27, 9, 3, 3 and 3, with an explicitly compatible Cayley rotation and reflection. The protected ordinary trace and power readouts verify the cyclic norm relations, exact norm and genus kernels and extension factorization, the nonzero fixed mark and the two primitive lengths. Explicit injective torsion-coordinate maps have exactly the three-torsion elements as their images, giving upper and lower ranks five and two. This is an abstract finite class-module counterexample to forcing rank three at the first deep boundary for p equal to three. The arbitrary odd-prime family is written separately; no actual number-field or golden Wall–Sun–Sun prime realization is asserted."))),
                DescribeRole.Theorem))));
}
