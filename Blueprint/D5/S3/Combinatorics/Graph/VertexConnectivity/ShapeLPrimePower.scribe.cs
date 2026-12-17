using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLPrimePowerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLPrimePower.";
    private const string ProductWitness =
        "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of shape (L) is six at degree 3p^e + 1 for primes p ≥ 3 and e ≥ 2.",
        H("Vertex connectivity in shape (L) at odd prime-power parameters"),
        Blocks(
            Describe.Lean(DescribeId.Create("prime-power-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_three_mul_prime_power_add_one"),
                H("The lower bound for odd prime powers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Let p ≥ 3 be prime, let e ≥ 2 be a natural number, and put q = p^e. "
                        + "Every finite connected simple (3q + 1)-regular graph of shape (L) under the "
                        + "full automorphism group has vertex connectivity at least six.")),
                    Paragraph(Text(
                        "A cut of size at most five gives an atom whose vertices have either one or two "
                        + "crossing neighbors. In the two-neighbor case, the label-pair intersection "
                        + "count forces distinct pairs at all atom vertices. The boundary supplies at "
                        + "most ten pairs, fewer than the number of atom vertices.")),
                    Paragraph(Text(
                        "In the one-neighbor case the atom has odd internal degree 3q, so its internal "
                        + "arcs are transitive under the automorphisms preserving the atom. Each vertex "
                        + "has q neighbors in each of three other label fibers. Each boundary label "
                        + "has a fiber of size t with 2t = 3q + 1.")),
                    Paragraph(Text(
                        "With four boundary labels, the relation between any two fibers is q-regular. "
                        + "A Sylow p-subgroup of a left vertex stabilizer is transitive on its q right "
                        + "neighbors. The fixed-point count of this subgroup on the left fiber is "
                        + "congruent to (p + 1)/2 modulo p, so at least two left vertices are fixed. "
                        + "Their neighborhoods each meet and then contain that right orbit because "
                        + "t − q < q. The classes of equal left neighborhoods have a common size dividing "
                        + "both t and q. Those two numbers are coprime, so each class is a singleton.")),
                    Paragraph(Text(
                        "With five boundary labels, the projected graph on the labels is simple and "
                        + "regular of degree at least three. Handshaking forces degree four. "
                        + "The stabilizer of a label acts transitively on the four other labels. A vertex "
                        + "in a fiber omits one of those labels, and the omission classes have equal "
                        + "size t/4. Fix an arc with endpoint labels a and b whose source omits c. "
                        + "Among the source's q neighbors in fiber b, omission a is impossible. "
                        + "The class omitting c has size t/4, and the two other possible classes have "
                        + "combined size t/2 < q. There are arcs with both equal and unequal omissions, "
                        + "contradicting arc transitivity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-power-attainment"),
                DeclarationHandle.Create(Prefix + "exists_three_mul_prime_power_add_one_shapeL"),
                H("Attainment for odd prime powers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "For each prime p ≥ 3 and natural number e ≥ 2, a finite connected simple "
                        + "(3p^e + 1)-regular graph of shape (L) under its full automorphism group "
                        + "attains vertex connectivity six.")),
                    Paragraph(
                        Ref(ProductWitness),
                        Text(" gives a graph on two copies of a product of a three-element set with "
                            + "an s-element set, together with six boundary vertices. Take "
                            + "s = (3p^e + 1)/2. The degree is 2s and the six boundary vertices form "
                            + "a cut. The lower bound gives equality."))),
                DescribeRole.Theorem))));
}
