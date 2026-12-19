using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Cactus;

internal sealed class MaximumEndpointDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/Combinatorics/dossouoloryalghafrignonlonfoun2026extremalcacti");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For order n and d cycles of common length k at least three, the bridge count is e=n-1-d(k-1). The sharp maximum is attained by identifying one vertex of each cycle and each bridge to a common root. This answers the maximum direction of §5.3(3). <https://arxiv.org/pdf/2612.02504v1#page=17>",
        H("Sharp maximum with equality and attainment"),
        Blocks(
            Describe.Lean(DescribeId.Create("cactus-index"),
                DeclarationHandle.Create(Prefix + "Index"), H("Indices of the bundle pieces"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Index the d cycles and e edges by the disjoint sum of their two finite index types."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-size"),
                DeclarationHandle.Create(Prefix + "size"), H("Order of a bundle piece"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cycle index types have size m+3. Edge index types have size two."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-zero"),
                DeclarationHandle.Create(Prefix + "zero"), H("The chosen piece root"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The point with coordinate zero is the vertex identified with the common bundle root."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-piece"),
                DeclarationHandle.Create(Prefix + "piece"), H("A cycle or bridge piece"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each cycle index carries a standard cycle of order m+3. Each bridge index carries the complete graph on two vertices."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-carrier"),
                DeclarationHandle.Create(Prefix + "Carrier"), H("The canonical bundle carrier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The carrier has one common root and the disjoint sum of the nonroot vertices of the indexed pieces."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-embed"),
                DeclarationHandle.Create(Prefix + "embed"), H("Embedding an indexed piece"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Map its chosen root to the common root and label each other vertex by its piece index and its original coordinate."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-bundle"),
                DeclarationHandle.Create(Prefix + "bundle"), H("The canonical bundle graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Include the edges of each indexed piece under its embedding into the common carrier. An empty collection of pieces gives a singleton graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cactus-canonical-iso"),
                DeclarationHandle.Create(Prefix + "canonical_iso"), H("Every centered cactus is the canonical bundle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let G be a finite connected edge-set cactus with exactly d cycle edge sets, all of length m+3, and exactly e bridges. Suppose r belongs to every block. Then Nonempty (bundle m d e ≃g G). Match the blocks and rotate each cycle or swap each bridge to align the roots."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-maximum-iso"),
                DeclarationHandle.Create(Prefix + "maximum_iso"), H("Equality as a graph isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Let G be a finite connected edge-set cactus with exactly d cycles of length m+3 and order 1+e+d(m+2). Its total count is at most maximumValue (m+3) d e. Equality holds if and only if Nonempty (bundle m d e ≃g G)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-bundle-connected"),
                DeclarationHandle.Create(Prefix + "bundle_connected"), H("Connectivity of the canonical bundle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every piece is connected through the common root, so every vertex reaches it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-bundle-parameters"),
                DeclarationHandle.Create(Prefix + "bundle_parameters"), H("Parameters of the canonical bundle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The bundle is a connected edge-set cactus with exactly d cycles, each of length m+3. Each simple cycle stays within a single piece."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-bundle-order"),
                DeclarationHandle.Create(Prefix + "bundle_order"), H("Order of the canonical bundle"),
                StatementSource.FromAuthor(Disp(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("order"))), [new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("bundle"))), [FormulaDsl.Id("m"), FormulaDsl.Id("d"), FormulaDsl.Id("e")])]), Sp, Eq, Sp, Seq(Seq(D(1), Sp, Plus, Sp, FormulaDsl.Id("e")), Sp, Plus, Sp, Seq(FormulaDsl.Id("d"), Sp, Cdot, Sp, Parenthesized(Seq(FormulaDsl.Id("m"), Sp, Plus, Sp, D(2)))))))), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count one shared vertex and all the remaining vertices of each piece. The order is 1+e+d(m+2)."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-parameters-iso"),
                DeclarationHandle.Create(Prefix + "parameters_iso"), H("Parameters under relabeling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Graph isomorphism preserves connectivity, the edge-set cactus property, uniformity, and the number of cycles."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-first-maximum"),
                DeclarationHandle.Create(Prefix + "first_maximum"), H("The sharp maximum and all equality cases"),
                StatementSource.FromAuthor(Disp(Seq(Parenthesized(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("total"))), [FormulaDsl.Id("G")]), Sp, Le, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("maximumValue"))), [FormulaDsl.Id("k"), FormulaDsl.Id("d"), FormulaDsl.Id("e")]))), Sp, Land, Sp, Parenthesized(Seq(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("total"))), [FormulaDsl.Id("G")]), Sp, Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("maximumValue"))), [FormulaDsl.Id("k"), FormulaDsl.Id("d"), FormulaDsl.Id("e")])), Sp, Leftrightarrow, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("Iso"))), [new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("bundle"))), [Seq(FormulaDsl.Id("k"), Sp, Minus, Sp, D(3)), FormulaDsl.Id("d"), FormulaDsl.Id("e")]), FormulaDsl.Id("G")])))))), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Let V be a finite vertex type and G a simple graph on V. Let n, k, and d be natural numbers with k ≥ 3 and |V| = n. Assume HasParameters G k d: G is connected, is an edge-set cactus, and has exactly d cycle edge sets, each of length k. Put e = n−1−d(k−1). The isomorphism predicate in the formula is Nonempty (bundle (k−3) d e ≃g G). The total counts nonempty connected induced vertex sets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cactus-attains-first-maximum"),
                DeclarationHandle.Create(Prefix + "attains_first_maximum"), H("Attainment for every feasible order"),
                StatementSource.FromAuthor(Disp(Seq(Exists, Sp, FormulaDsl.Id("H"), Sp, Colon, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("SimpleGraph"))), [new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("Fin"))), [FormulaDsl.Id("n")])]), Comma, Sp, Seq(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("HasParameters"))), [FormulaDsl.Id("H"), FormulaDsl.Id("k"), FormulaDsl.Id("d")]), Sp, Land, Sp, Parenthesized(Seq(new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("total"))), [FormulaDsl.Id("H")]), Sp, Eq, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("maximumValue"))), [FormulaDsl.Id("k"), FormulaDsl.Id("d"), FormulaDsl.Id("e")])))), Sp, Land, Sp, new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("Iso"))), [new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("bundle"))), [Seq(FormulaDsl.Id("k"), Sp, Minus, Sp, D(3)), FormulaDsl.Id("d"), FormulaDsl.Id("e")]), FormulaDsl.Id("H")]))))), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("For natural numbers n, k, and d with k ≥ 3 and 1+d(k−1) ≤ n, put e = n−1−d(k−1). There exists a single simple graph H on Fin n satisfying all three conclusions in the display: HasParameters H k d, the stated total, and Nonempty (bundle (k−3) d e ≃g H). Here HasParameters H k d means that H is a connected edge-set cactus with exactly d cycle edge sets, each of length k."))), DescribeRole.Theorem)),
        []));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
