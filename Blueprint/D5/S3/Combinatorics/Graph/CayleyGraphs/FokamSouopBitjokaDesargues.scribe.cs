using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class FokamSouopBitjokaDesarguesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/fokamsouopbitjoka2026deficiency");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tight degree counting and Fourier separation exclude the Desargues graph at order 30 and degree six.",
        H("Structural exclusion of the tight Desargues candidate"),
        Blocks(
            Describe.Lean(DescribeId.Create("desargues-pair"),
                DeclarationHandle.Create(Prefix + "Pair"), H("Two-element vertex labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pair is the subtype of finite subsets of Fin 5 with cardinality two. "
                    + "These subsets label the vertices on each sheet of the bipartite Kneser graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("desargues-petersen"),
                DeclarationHandle.Create(Prefix + "Petersen"), H("Petersen graph on the labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two labels are adjacent exactly when their two-element subsets are disjoint."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("desargues-graph"),
                DeclarationHandle.Create(Prefix + "desargues"), H("Desargues graph"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("D"), Sp, Eq, Sp,
                    Call("BipartiteDoubleCover", Call("KG", D(5), D(2)))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each sheet consists of the two-element subsets of a five-element set. "
                    + "Edges join disjoint pairs on opposite sheets. In Proposition 4.11, complementing "
                    + "the three-element subsets of the middle layers of the five-cube gives this graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("desargues-pair-cardinality"),
                DeclarationHandle.Create(Prefix + "card_pair"), H("Ten labels per sheet"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("There are ten two-element subsets of a five-element set."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-graph-order"),
                DeclarationHandle.Create(Prefix + "desargues_order"), H("Twenty Desargues vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two disjoint copies of the label set give twenty vertices."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-graph-degree"),
                DeclarationHandle.Create(Prefix + "desargues_degree"), H("Desargues graph degree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each vertex has three neighbors on the opposite sheet."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-petersen-degree"),
                DeclarationHandle.Create(Prefix + "petersen_degree"), H("Petersen graph degree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each Petersen vertex has three neighbors. They are the pairs in "
                    + "the complement of its label."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-petersen-common-neighbor"),
                DeclarationHandle.Create(Prefix + "petersen_common_unique"), H("Uniqueness of a common neighbor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct Petersen vertices, any two common neighbors coincide."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-sheet-paths"),
                DeclarationHandle.Create(Prefix + "part_paths"), H("Paths within each sheet"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any two labels on a sheet there is an intermediate label "
                    + "that shares a neighbor with each endpoint. This gives a walk of length four "
                    + "in the double cover between the two vertices on that sheet."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("desargues-order-thirty-cyclic"),
                DeclarationHandle.Create(Prefix + "cyclic_equiv"), H("Cyclicity at order thirty"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite additive abelian group of cardinality thirty admits an "
                    + "additive equivalence with ZMod 30. Cauchy's theorem gives elements of orders two, "
                    + "three and five. Their sum has order thirty by commutativity and coprimality, "
                    + "so it generates the group."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("exclude-tight-desargues-candidate"),
                DeclarationHandle.Create(Prefix + "result"), H("No tight induced Cayley embedding"),
                StatementSource.FromAuthor(Disp(ResultStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The quantifier ranges over all finite additive commutative groups A and "
                        + "finite connection sets S that omit zero and are closed under negation. "
                        + "IndEmb is the type of adjacency-preserving and adjacency-reflecting injections.")),
                    Paragraph(Text("Fokam Souop and Bitjoka's Theorem 5.1 gives the SAT exclusion. "
                        + "Zixuan He gives a structural proof in Theorem 1 of A hand proof of the tight Desargues "
                        + "obstruction at order 30 (Zenodo v1.0, DOI 10.5281/zenodo.24765786). He uses a cyclotomic "
                        + "trace and rules out an order-ten part-preserving automorphism through its faithful "
                        + "action on the five ground points. See the tight Desargues candidate dossier for Problem 2.")),
                    Paragraph(Text("The order forces the host group to be cyclic. Tight degree counting "
                        + "makes the ten omitted vertices independent and fixes the number of omitted neighbors "
                        + "at every occupied vertex. The Lean proof uses the nonzero coefficient at frequency ten "
                        + "over the field of order 211 to rule out steps divisible by three. The finite-field "
                        + "residue identities then force the omitted vertices to form one coset modulo three.")),
                    Paragraph(Text("The other two cosets are the sheets. Distinct vertices on one sheet have "
                        + "Petersen adjacency exactly when they have no common neighbor in the occupied image. "
                        + "Translation within the coset preserves this relation. Two of the three steps at a "
                        + "vertex can be chosen from distinct inverse classes. Their commuting square gives "
                        + "two distinct common neighbors to a pair of distinct Petersen vertices, a contradiction."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula ResultStatement()
    {
        Formula a = F.Id("A"), s = F.Id("S");
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("A"), F.Id("Type"),
            Seq(OpenBracket, Call("AddCommGroup", a), CloseBracket, Sp,
                OpenBracket, Call("Finite", a), CloseBracket, Sp,
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("S"), Call("Finset", a),
                    Seq(Call("Card", a), Sp, Eq, Sp, D(3, 0), Sp, Land, Sp,
                        Call("Card", s), Sp, Eq, Sp, D(6), Sp, Land, Sp,
                        Call("Admissible", s), Sp, Rightarrow, Sp,
                        Call("IsEmpty", Call("IndEmb", F.Id("D"), Call("Cay", a, s)))))));
    }
}
