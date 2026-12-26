using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class RelativeCayleyCompositionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative Cayley composition kernels", H("Exact relative reflection-lattice inclusion and composition"), Blocks(
            Describe.Lean(DescribeId.Create("relative-cayley-composition-kernel"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeCayleyComposition.relative_cayley_composition_kernel"),
                H("Faithful intermediate lattice inclusion and exact higher Cayley kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a torsion-free-degree additive relative lattice with a higher rotation given by an actual cyclic power, the trace equation forces the higher Cayley transform to factor through the lower Cayley transform. Its lower Cayley preimage of the higher fixed lattice is exactly that fixed lattice. Consequently the intermediate negative reflection quotient acquires no new lower relations upstairs; the higher-to-lower composition kernel is precisely represented by the positive intermediate lattice and the explicit even trace factor. The actual number-field integral unit lattice, group-ring factor evenness, and exact finite cardinal and parity consequences remain written mathematics."))), DescribeRole.Theorem))));
}
