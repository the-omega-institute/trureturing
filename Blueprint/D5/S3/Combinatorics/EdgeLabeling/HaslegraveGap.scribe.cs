using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class HaslegraveGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/haslegrave2023sumindex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every gap occurs on infinitely many bipartite trees and the attainable index pairs are classified.",
        H("Haslegrave's bipartite index gap and the attainable pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-indices"),
                DeclarationHandle.Create(Prefix + "exact_indices"),
                H("Exact indices of the paired-grid trees"),
                StatementSource.FromAuthor(Disp(Seq(Open, D(0), Lt, F.Id("k"), Sp, Land, Sp, Sp, Open,
                    D(4), Times, Sp, F.Id("k"), Plus, D(1), Close, Caret, Grp(Seq(F.Id("k"), Minus,
                    D(1))), Leq, Sp, F.Id("r"), Sp, Land, Sp, Sp, Ell, Sp, Lt, F.Id("k"), Close, Sp,
                    Implies, Sp, Sp, Open, Seq(Operatorname, Grp(F.Id("sum"))), Open, Seq(Operatorname,
                    Grp(F.Id("T"))), Open, F.Id("k"), Comma, F.Id("r"), Comma, Ell, Sp, Close, Close, Eq,
                    F.Id("k"), Plus, D(1), Plus, Ell, Sp, Sp, Land, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("dif"))), Open, Seq(Operatorname, Grp(F.Id("T"))), Open, F.Id("k"), Comma,
                    F.Id("r"), Comma, Ell, Sp, Close, Close, Eq, F.Id("k"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The base-(r+1) code gives a separate injection for each upper bound. For sums, "
                    + "reflect the code in a constant on the second copy and use distinct values "
                    + "above that constant for the extra leaves. For differences, use twice the code "
                    + "and twice the code minus one on the two copies. A matching edge has length one "
                    + "and a parent edge has length 2(r+1)^i−1 in coordinate i. For the extra leaves "
                    + "use the first ℓ nonzero coordinate indices for lengths. The root degree and "
                    + "the bound from short walks prove the two reverse inequalities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gap-of-paired-grid"),
                DeclarationHandle.Create(Prefix + "gap_of_paired_grid"),
                H("Exact gap as the grid side varies"),
                StatementSource.FromAuthor(Disp(Seq(Open, Open, D(4), Times, Sp, Open, D(2), Times, Sp,
                    F.Id("g"), Plus, D(1), Close, Plus, D(1), Close, Caret, Grp(Seq(D(2), Times, Sp,
                    F.Id("g"))), Leq, Sp, F.Id("r"), Close, Sp, Implies, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("dif"))), Open, Seq(Operatorname, Grp(F.Id("T"))), Open, D(2), Times, Sp,
                    F.Id("g"), Plus, D(1), Comma, F.Id("r"), Comma, D(0), Close, Close, Sp, Minus, Sp,
                    Seq(Operatorname, Grp(F.Id("ceil"))), Open, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    Seq(Operatorname, Grp(F.Id("T"))), Open, D(2), Times, Sp, F.Id("g"), Plus, D(1),
                    Comma, F.Id("r"), Comma, D(0), Close, Close, Slash, D(2), Close, Sp, Eq, Sp,
                    F.Id("g")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With dimension 2g+1 and no added leaves, the sum index is 2g+2 and the "
                    + "difference index is 2g+1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-bipartite-tree-exact-gap"),
                DeclarationHandle.Create(Prefix + "exists_bipartite_tree_exact_gap"),
                H("Every nonnegative gap occurs"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("g"), Sp, InMacro, Sp, Sp,
                    Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Exists, Sp, Sp, F.Id("G"), Sp, InMacro, Sp,
                    Sp, Seq(Operatorname, Grp(F.Id("FiniteGraphs"))), Comma, Sp, Seq(Operatorname,
                    Grp(F.Id("Tree"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("Bipartite"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("dif"))), Open, F.Id("G"), Close, Sp, Minus, Sp, Seq(Operatorname,
                    Grp(F.Id("ceil"))), Open, Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"), Close,
                    Slash, D(2), Close, Sp, Eq, Sp, F.Id("g")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use dimension 2g+1 and choose the side parameter equal to its threshold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-bipartite-tree-gap-gt"),
                DeclarationHandle.Create(Prefix + "exists_bipartite_tree_gap_gt"),
                H("Question 5.1 has an affirmative answer"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("B"), Sp, InMacro, Sp, Sp,
                    Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Exists, Sp, Sp, F.Id("G"), Sp, InMacro, Sp,
                    Sp, Seq(Operatorname, Grp(F.Id("FiniteGraphs"))), Comma, Sp, Seq(Operatorname,
                    Grp(F.Id("Tree"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("Bipartite"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp, F.Id("B"), Sp, Lt,
                    Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Sp, Minus, Sp,
                    Seq(Operatorname, Grp(F.Id("ceil"))), Open, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    F.Id("G"), Close, Slash, D(2), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Haslegrave asks in Section 5, printed page 9, whether the difference index "
                    + "minus the ceiling of half the sum index can be arbitrarily large on bipartite "
                    + "graphs. Apply the exact-gap theorem at B+1. The bipartite sign-change bound "
                    + "makes the natural subtraction agree with signed subtraction. Natural division "
                    + "of the sum index plus one by two implements the ceiling."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pairwise-nonisomorphic-gap-trees"),
                DeclarationHandle.Create(Prefix + "pairwise_nonisomorphic_gap_trees"),
                H("Infinitely many trees for each prescribed gap"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("g"), Sp, InMacro, Sp, Sp,
                    Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Open, Forall, Sp, Sp, F.Id("i"), Sp, InMacro,
                    Sp, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Seq(Operatorname, Grp(F.Id("Tree"))),
                    Open, Seq(Operatorname, Grp(F.Id("T"))), Underscore, F.Id("i"), Close, Sp, Land, Sp,
                    Sp, Seq(Operatorname, Grp(F.Id("Bipartite"))), Open, Seq(Operatorname,
                    Grp(F.Id("T"))), Underscore, F.Id("i"), Close, Sp, Land, Sp, Sp, Seq(Operatorname,
                    Grp(F.Id("dif"))), Open, Seq(Operatorname, Grp(F.Id("T"))), Underscore, F.Id("i"),
                    Close, Minus, Seq(Operatorname, Grp(F.Id("ceil"))), Open, Seq(Operatorname,
                    Grp(F.Id("sum"))), Open, Seq(Operatorname, Grp(F.Id("T"))), Underscore, F.Id("i"),
                    Close, Slash, D(2), Close, Eq, F.Id("g"), Close, Sp, Land, Sp, Sp, Open, Forall, Sp,
                    Sp, F.Id("i"), Comma, F.Id("j"), Sp, InMacro, Sp, Sp, Seq(Mathbb, Grp(F.Id("N"))),
                    Comma, Sp, F.Id("i"), Neq, Sp, F.Id("j"), Sp, Implies, Sp, Sp, Neg, Sp, Open,
                    Seq(Operatorname, Grp(F.Id("T"))), Underscore, F.Id("i"), Sp, Sim, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("T"))), Underscore, F.Id("j"), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each g set k=2g+1 and r₀=(4k+1)^(2g), and put T_i=T(k,r₀+i,0). The order "
                    + "2(r₀+i+1)^k is strictly increasing in i, so two different indices give graphs "
                    + "with no isomorphism."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-indices"),
                DeclarationHandle.Create(Prefix + "bipartite_indices"),
                H("Necessary conditions on both indices"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Operatorname, Grp(F.Id("Bipartite"))), Open,
                    F.Id("G"), Close, Sp, Implies, Sp, Sp, Open, Open, Seq(Operatorname,
                    Grp(F.Id("sum"))), Open, F.Id("G"), Close, Eq, D(0), Sp, Land, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Eq, D(0), Close, Sp, Lor,
                    Sp, Sp, Open, Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"), Close, Eq, D(1),
                    Sp, Land, Sp, Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Eq,
                    D(1), Close, Sp, Lor, Sp, Sp, Open, Seq(Operatorname, Grp(F.Id("dif"))), Open,
                    F.Id("G"), Close, Plus, D(1), Leq, Sp, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    F.Id("G"), Close, Sp, Land, Sp, Sp, Seq(Operatorname, Grp(F.Id("sum"))), Open,
                    F.Id("G"), Close, Leq, Sp, D(2), Times, Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open,
                    F.Id("G"), Close, Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An edgeless graph has both indices zero. Sum index one forces a nonempty "
                    + "matching with possible isolated vertices. For larger sum index the sign change "
                    + "and odd-center fold give the two bounds."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-bipartite-tree-indices"),
                DeclarationHandle.Create(Prefix + "exists_bipartite_tree_indices"),
                H("Every admissible pair is realized by a tree"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("m"), Comma, F.Id("k"), Sp,
                    InMacro, Sp, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Open, Open, F.Id("m"), Eq,
                    D(0), Sp, Land, Sp, Sp, F.Id("k"), Eq, D(0), Close, Sp, Lor, Sp, Sp, Open, F.Id("m"),
                    Eq, D(1), Sp, Land, Sp, Sp, F.Id("k"), Eq, D(1), Close, Sp, Lor, Sp, Sp, Open,
                    F.Id("k"), Plus, D(1), Leq, Sp, F.Id("m"), Sp, Land, Sp, Sp, F.Id("m"), Leq, Sp, D(2),
                    Times, Sp, F.Id("k"), Close, Close, Sp, Implies, Sp, Sp, Exists, Sp, Sp, F.Id("G"),
                    Sp, InMacro, Sp, Sp, Seq(Operatorname, Grp(F.Id("FiniteGraphs"))), Comma, Sp,
                    Seq(Operatorname, Grp(F.Id("Tree"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("Bipartite"))), Open, F.Id("G"), Close, Sp, Land, Sp, Sp,
                    Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"), Close, Eq, F.Id("m"), Sp, Land,
                    Sp, Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Eq, F.Id("k")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the singleton for (0,0) and the single edge for (1,1). For the interval "
                    + "k+1 ≤ m ≤ 2k, add ℓ=m−k−1 leaves to the paired-grid tree of dimension k. Then "
                    + "ℓ<k, so the extra leaves reuse available differences."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bipartite-indices-attainable-iff"),
                DeclarationHandle.Create(Prefix + "bipartite_indices_attainable_iff"),
                H("Classification of attainable pairs"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, Sp, F.Id("m"), Comma, F.Id("k"), Sp,
                    InMacro, Sp, Sp, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp, Open, Exists, Sp, Sp,
                    F.Id("G"), Sp, InMacro, Sp, Sp, Seq(Operatorname, Grp(F.Id("FiniteGraphs"))), Comma,
                    Sp, Seq(Operatorname, Grp(F.Id("Bipartite"))), Open, F.Id("G"), Close, Sp, Land, Sp,
                    Sp, Seq(Operatorname, Grp(F.Id("sum"))), Open, F.Id("G"), Close, Eq, F.Id("m"), Sp,
                    Land, Sp, Sp, Seq(Operatorname, Grp(F.Id("dif"))), Open, F.Id("G"), Close, Eq,
                    F.Id("k"), Close, Sp, Iff, Sp, Sp, Open, Open, F.Id("m"), Eq, D(0), Sp, Land, Sp, Sp,
                    F.Id("k"), Eq, D(0), Close, Sp, Lor, Sp, Sp, Open, F.Id("m"), Eq, D(1), Sp, Land, Sp,
                    Sp, F.Id("k"), Eq, D(1), Close, Sp, Lor, Sp, Sp, Open, F.Id("k"), Plus, D(1), Leq, Sp,
                    F.Id("m"), Sp, Land, Sp, Sp, F.Id("m"), Leq, Sp, D(2), Times, Sp, F.Id("k"), Close,
                    Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Necessity holds on every finite bipartite graph and sufficiency already holds "
                    + "on finite bipartite trees. In the formula, a finite graph includes its finite "
                    + "vertex carrier, so the quantifier includes the carrier and the graph."))), DescribeRole.Theorem))));
}
