using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class CayleyProductDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/CayleyProduct.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumRouting/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two factor exponentials with row shifts of orders two and three give 30 ordered transfers on one six-element orbit.",
        H("Cartesian products of oriented Cayley walks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("product-assembly"),
                DeclarationHandle.Create(Prefix + "six_vertex_mst"),
                H("Product transfer with two factor shifts"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("U"), Open, Tau, Close, Eq, F.Id("M"), Underscore, Grp(F.Id("g"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let Q and D be finite groups with decidable equality, with Q nonabelian. Let S ⊆ Q " +
                        "and T ⊆ D each be disjoint from its inverse and generate its group. Write A_S and A_T for " +
                        "their skew adjacencies in the paper’s convention. For any positive real τ, suppose " +
                        "exp(τA_S) = M_q and exp(τA_T) = M_d with q of order two and d of order three. " +
                        "The row shift M_h has its unit at (x,xh).")),
                    Paragraph(Text("Put C = (S × {1}) ∪ ({1} × T), g = (q,d), and U(t) = exp(tA), where A is the " +
                        "skew adjacency for arcs x → xh with h ∈ C. The product group is nonabelian, C is " +
                        "inverse-disjoint, and the undirected support is connected. The element g has order six " +
                        "and U(τ) is the displayed row shift. The orbit W = {g⁰,…,g⁵} equals the subgroup of " +
                        "integer powers of g. It has six vertices and 30 ordered distinct pairs.")),
                    Paragraph(Text("For every ordered distinct pair u,v ∈ W, some natural n with 0 < n < 6 has " +
                        "nτ > 0, |U(nτ)_(v,u)| = 1 and U(nτ)e_u = e_v, so the column transfer has phase +1.")),
                    Paragraph(Text("The two lifted adjacency matrices commute, so their exponential at τ is the Kronecker " +
                        "product of the factor exponentials. The column at x moves to xg⁻¹. For u = gⁱ and " +
                        "v = gʲ take n to be the residue of i−j modulo six."))),
                DescribeRole.Theorem)),
        []));
}
