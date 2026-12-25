using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;

internal sealed class NonlinearCoverLocalityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Abstract nonlinear observation locality",
        H("Abstract nonlinear observation locality"), Blocks(
            Describe.Lean(DescribeId.Create("nonlinear-predecessor-propagation"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverLocality.propagation"),
                H("Exact observation propagation under the predecessor condition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any observation, two update maps, relation, source set, and indexed " +
                    "predecessor family satisfying the stated one-way implication, the observations " +
                    "of the iterated first map agree exactly with those of the fixed point of the " +
                    "second map. No particular distance-to-source construction is required."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonlinear-fixed-point-locality"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverLocality.nonlinear_locality"),
                H("Exponential fixed-point observation sensitivity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Exact predecessor propagation, the fixed-point perturbation estimate and the " +
                    "iterated contraction bound give the stated exponential observation error. " +
                    "The theorem is independent of any finite owner-carrier instance. The actual " +
                    "physical interval derivative certificate remains separate written mathematics."))),
                DescribeRole.Theorem))));
}
