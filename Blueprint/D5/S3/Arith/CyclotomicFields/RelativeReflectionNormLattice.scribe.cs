using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class RelativeReflectionNormLatticeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative reflection norm lattice", H("Exact signed Cayley lattice and trace-norm kernel"), Blocks(
            Describe.Lean(DescribeId.Create("relative-reflection-norm-lattice"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/RelativeReflectionNormLattice.relative_reflection_norm_lattice"),
                H("Exact relative two-reflection lattice quotient and its norm kernel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For additive lattices with invertible doubling, an injective extended lower lattice, a cyclic trace norm, and a Cayley transform of the relative rotation, every element splits into its two reflection signs. A negative element lies in the lower lattice plus the two literal reflection-fixed lattices exactly when it lies in the negative lower lattice plus the Cayley image of the positive lattice. Its norm is a degree multiple of a lower element exactly when it differs from an extended negative lower element by a negative norm-zero representative. When degree multiplication is injective on the lower lattice, a negative norm-zero element lies in the original reflection lattice exactly when it is already a positive Cayley image. These identify the exact representative-level signed quotient and kernel; the number-field unit lattice, ambiguity, cohomology and cardinal index attachments remain written mathematics."))), DescribeRole.Theorem))));
}
