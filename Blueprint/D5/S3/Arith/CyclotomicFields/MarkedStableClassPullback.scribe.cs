using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class MarkedStableClassPullbackDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Marked stable cyclic class pullback",
        H("Marked stable cyclic class pullback"), Blocks(
            Describe.Lean(DescribeId.Create("marked-stable-class-pullback"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/MarkedStableClassPullback.marked_stable_class_pullback"),
                H("The norm and genus jointly recover the marked stable class model, including its augmentation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the supplied surjective class-model norm and upper cyclic genus, with exact norm and genus kernels and compatible reduction, a fixed norm-zero mark of sharp genus depth yields the entire lower scalar augmentation cutoff by the previous marked theorem. The upper class is then uniquely determined by every compatible pair of lower class and upper genus, using the actual canonical reduction of the two modular rings. The norm also gives unique lifts between the actual upper and lower augmentation images and detects annihilation by the upper augmentation. Neither disjointness of the scalar kernel and augmentation image nor the pullback is assumed. This is a conditional additive class model; actual anti-ray number fields, Hilbert class fields, reflection and integral-unit norm quotients remain part of the separate written mathematical proof."))), DescribeRole.Theorem))));
}
