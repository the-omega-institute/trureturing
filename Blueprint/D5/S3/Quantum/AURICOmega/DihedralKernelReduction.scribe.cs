using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class DihedralKernelReductionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which group-kernel readings occur at a fixed rotation and reflection?",
        H("Fixed dihedral probes for overlap and order discrepancy"),
        Blocks(
            Paragraph(Text("Let K be a symmetric, entrywise nonnegative real group kernel, " +
                "normalized on the diagonal, invariant under common left and right translation, " +
                "and positive semidefinite on every finite indexed list with real coefficients. " +
                "For probes g,h the overlap is t = K(1,g) and the order discrepancy is J = 1 − K(gh,hg).")),
            Describe.Lean(DescribeId.Create("dihedral-profile-transfer"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.dihedral_profile_transfer"),
                H("One profile for the source and its fixed dihedral realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a source group in any universe, gⁿ=1 supplies one even, " +
                    "normalized, entrywise nonnegative positive definite profile F on ZMod(2n) " +
                    "with F(1)=t and F(2)=1−J. Its zero extension on reflections defines a kernel " +
                    "on the fixed dihedral carrier with overlap t, zero contrast and discrepancy J " +
                    "at the unit rotation and the reflection about zero. When K has rational entries, " +
                    "the same F and its dihedral kernel both take rational values. For n>0 this " +
                    "carrier has 4n elements, and for n=0 its rotations form the integer line."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attainable-integer-profile"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/DihedralKernelReduction.attainable_iff_profile"),
                H("Exact attainable pairs from integer profiles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix any type universe. A group in that universe realizes " +
                    "a real pair (t,J) exactly when an integer profile as above has F(1)=t and " +
                    "F(2)=1−J. The reverse implication transports the kernel of the zero extension " +
                    "on the infinite dihedral group into the chosen universe."))),
                DescribeRole.Theorem),
            Paragraph(Text("On the two cyclic dials the path reaches (k,−k) at time 2k and " +
                "(k+1,−k) at time 2k+1. A displacement agrees with one from the origin up to " +
                "interchange and simultaneous inversion. Each difference table is therefore a Gram " +
                "table. Zero extension gives two positive semidefinite blocks and zero between them.")),
            Paragraph(Text("The relation gⁿ=1 makes the source power map factor through the " +
                "cyclic dial. It matters even at n=1. The equality kernel on the symmetries of " +
                "a triangle gives J=1 for a unit rotation and a reflection, since they do not " +
                "commute. A period-one target has ZMod(2) as its rotation group, so F(2)=F(0)=1 " +
                "forces J=0. The triangle rotation fails the prescribed period-one hypothesis.")),
            Paragraph(Text("Quantum Geometry §25.1.4 states the periodic transfer and its " +
                "rational-entry implication, then identifies the unrestricted readings by the integer converse. " +
                "[Bilingual manuscript passage](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7250611961)"))),
        []));
}
