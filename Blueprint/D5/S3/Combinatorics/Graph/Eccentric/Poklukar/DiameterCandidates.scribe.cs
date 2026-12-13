using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Eccentric.Poklukar;

internal sealed class PoklukarDiameterCandidatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphMetrics/poklukar2026extremaltrees");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each nonempty residue class modulo twice the leaf cap contributes at most two diameters. The score uses the signed budget n−1−d and the full groups and remainder correction from ScoreSums.",
        H("Explicit candidates for all maximizing diameters"),
        Blocks(
            Describe.Lean(DescribeId.Create("poklukar-diametercandidates-score-on-residue"),
                DeclarationHandle.Create(Prefix + "score_on_residue"), H("The residue-class quadratic"),
                StatementSource.FromAuthor(Disp(score_on_residue())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n, c, s and k be integers with c nonzero. Put d = s+2ck, r = (n−1−s) mod c, m = n−1−r and q = (n−1−s) div c. A, B and C denote the leading, linear and constant coefficients of the quadratic, with integer inputs cast to rationals. The leaf-budget remainder and the parities of the diameter and quotient are fixed on each residue class. In these coordinates Equation (8) is a quadratic in the diameter."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-diametercandidates-residue-argmax-iff"),
                DeclarationHandle.Create(Prefix + "residue_argmax_iff"), H("Rounded and clipped vertices in each class"),
                StatementSource.FromAuthor(Disp(residue_argmax_iff())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n, c, s and k be integers with c at least two. Let L and U be the first and last feasible lattice indices of the class s, and assume L is at most U. Set f(j) to the score at s+2cj. The symbols kfloor and kceil denote the clamped floor and ceiling indices. The leading coefficient is negative in the source degree range. Taking the floor and ceiling of the vertex in integer lattice coordinates and clipping to the feasible interval supplies both possible maximizers of the class."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("poklukar-diametercandidates-maximizesscore-iff"),
                DeclarationHandle.Create(Prefix + "maximizesScore_iff"), H("All winners across the candidate set"),
                StatementSource.FromAuthor(Disp(maximizesScore_iff())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n, c and d be integers with c at least two. MaximizesScore means d is feasible and its rational score is at least that of every feasible integer diameter. Compare the exact rational score over the union of the class candidates. The equivalence preserves every tied winner. Representatives are selected from the 2c integers from 0 through 2c−1. Discarding empty classes can only reduce that count. Each remaining class supplies at most two diameters, one from the clamped floor and one from the clamped ceiling. Their union therefore has at most 4c distinct diameters. For c = Δ−2, at most 4(Δ−2) distinct candidate scores suffice to find all winners."))), DescribeRole.Theorem)
        ), []));

    private static Formula score_on_residue() => Seq(
        Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("n"), Comma, F.Id("c"), Comma,
        F.Id("d"), Close, Eq, F.Id("A"), Open, F.Id("c"),
        Close, Cdot, Sp, new Formula.Power(F.Id("d"), D(2)), Plus, F.Id("B"),
        Open, F.Id("c"), Comma, F.Id("m"), Comma, F.Id("r"),
        Close, Cdot, Sp, F.Id("d"), Plus, F.Id("C"),
        Open, F.Id("n"), Comma, F.Id("c"), Comma, F.Id("m"),
        Comma, F.Id("r"), Comma, Seq(Operatorname, Grp(F.Id("parity"))), Open, F.Id("s"),
        Close, Comma, Seq(Operatorname, Grp(F.Id("parity"))), Open, F.Id("q"), Close,
        Close);

    private static Formula residue_argmax_iff() => Seq(
        Seq(Operatorname, Grp(F.Id("ArgmaxOn"))), Open, F.Id("f"), Comma, F.Id("L"), Comma,
        F.Id("U"), Comma, F.Id("k"), Close, Leftrightarrow, Sp,
        Open, F.Id("k"), Eq, Seq(Operatorname, Grp(F.Id("kfloor"))), Land, Sp,
        F.Id("f"), Open, Seq(Operatorname, Grp(F.Id("kceil"))), Close, Le, Sp,
        F.Id("f"), Open, Seq(Operatorname, Grp(F.Id("kfloor"))), Close, Close, Lor,
        Sp, Open, F.Id("k"), Eq, Seq(Operatorname, Grp(F.Id("kceil"))), Land,
        Sp, F.Id("f"), Open, Seq(Operatorname, Grp(F.Id("kfloor"))), Close, Le,
        Sp, F.Id("f"), Open, Seq(Operatorname, Grp(F.Id("kceil"))), Close, Close);

    private static Formula maximizesScore_iff() => Seq(
        Seq(Operatorname, Grp(F.Id("MaximizesScore"))), Open, F.Id("n"), Comma, F.Id("c"), Comma,
        F.Id("d"), Close, Leftrightarrow, Sp, F.Id("d"), InMacro,
        Sp, Seq(Operatorname, Grp(F.Id("Candidates"))), Open, F.Id("n"), Comma, F.Id("c"),
        Close, Land, Sp, Open, Forall, Sp,
        F.Id("e"), InMacro, Sp, Seq(Operatorname, Grp(F.Id("Candidates"))), Open, F.Id("n"),
        Comma, F.Id("c"), Close, Comma, Seq(Operatorname, Grp(F.Id("score"))), Open,
        F.Id("n"), Comma, F.Id("c"), Comma, F.Id("e"), Close,
        Le, Sp, Seq(Operatorname, Grp(F.Id("score"))), Open, F.Id("n"), Comma,
        F.Id("c"), Comma, F.Id("d"), Close, Close);
}
