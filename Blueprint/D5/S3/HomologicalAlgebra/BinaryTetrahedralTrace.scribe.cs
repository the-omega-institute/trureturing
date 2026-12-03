using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra;

internal sealed class BinaryTetrahedralTraceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/HomologicalAlgebra/BinaryTetrahedralTrace.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed finite state sum for the genus-two pants and transport equations.",
        H("Binary tetrahedral genus-two trace"),
        Blocks(
            Paragraph(Text(
                "Double a pair of pants and use the path through seam zero as the tree edge. " +
                "Its holonomy is the identity. The two seam products are read in the " +
                "same cyclic order, with the back seam values conjugated by the connecting paths. " +
                "The transport equations for the simultaneous seam rotation and squared twists " +
                "relate consecutive seams by front-time conjugation and insert the square of " +
                "the target seam into the connecting path.")),
            Paragraph(Text(
                "Write g for the initial seam and u and v for the front and back time values. " +
                "The first two transport steps reconstruct both remaining seams and paths. " +
                "The two pants products require the cube of gu to equal the cube of u and " +
                "the cube of gv to equal the cube of v. The first equality closes the seam " +
                "cycle. The last path equation requires the cube of v to be the inverse " +
                "sixth power of g times the cube of u. These equations give a bijection " +
                "with the original based assignments in any group.")),
            Paragraph(Text(
                "For the binary tetrahedral group, the order-three action cycles i, j and k " +
                "in the quaternion group. The phase rule uses the product of the two " +
                "quaternion quotient coordinates on the lifted seams. In the quaternion " +
                "fibre case each seam contributes once. Otherwise a quaternion seam " +
                "contributes its three cyclic conjugates and a seam outside the quaternion " +
                "subgroup contributes its cube.")),
            Law("phase_and_generation", "Negative phase and generation",
                "For every assignment satisfying the pants and transport equations, " +
                "the parity is one exactly when the initial seam is a noncentral quaternion. " +
                "For such a seam the front time projects nontrivially to the cyclic quotient. " +
                "Products of powers of the first two seams and the front time give all " +
                "24 elements, so the assignment is surjective."),
            Law("phase_counts_and_traces", "Based counts and normalized traces",
                "For either sign, the cardinality of the original based solutions equals " +
                "the finite count on triples. There are 456 positive and 192 negative " +
                "assignments. Dividing the total and signed difference by 24 gives " +
                "27 and 11, respectively. The finite calculation takes the " +
                "mapping-torus presentation and lifted-seam rule as its topological inputs."))));

    private static DocumentBlock Law(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("binary-tetrahedral-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
