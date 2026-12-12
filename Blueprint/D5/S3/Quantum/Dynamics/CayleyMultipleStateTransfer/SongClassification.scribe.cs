using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class SongClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    private static DocumentBlock Description(string id, string name, string title, DescribeRole role,
        string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Precisely the one-, two-, three-, four- and six-point grids occur in the connected oriented Cayley branch.",
        H("Connected oriented Cayley realizations in Song Question 4"),
        Blocks(
            Description("contract-cayley-realizable", "CayleyRealizable", "Cayley realizability",
                DescribeRole.Definition, "For a given residue set Λ and Lean universe, CayleyRealizable(Λ) holds exactly when there " +
                    "exist a group G in that universe with finite enumeration and decidable equality, a connection " +
                    "set S, a vertex u and a real time T for which Realizes S u T Λ holds."),
            Paragraph(Text("Song asks in Question 4, “Which finite sets Λ ⊂ ℝ/ℤ containing zero and " +
                "satisfying condition (iv) of Theorem 1.1 can be realized by connected regular mixed " +
                "graphs? Which can be realized by connected oriented Cayley graphs?”")),
            Describe.Lean(
                DescribeId.Create("song-question-four-cayley-branch"),
                DeclarationHandle.Create(Prefix + "question4_cayley_classification"),
                H("Exact classification"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Seq(Amp, Operatorname, Grp(F.Id("Question4Input")), Open, Lambda, Close, Sp, Land, Sp,
                        Operatorname, Grp(F.Id("CayleyRealizable")), Open, Lambda, Close),
                    Seq(Amp, Sp, Iff, Sp, Exists, Sp, F.Id("h"), InMacro, Sp,
                        OpenBrace, D(1), Comma, D(2), Comma, D(3), Comma, D(4), Comma, D(6),
                        CloseBrace, Comma, Sp, Lambda, Eq,
                        Frac, Grp(D(1)), Grp(F.Id("h")), Mathbb, Grp(F.Id("Z")),
                        Slash, Mathbb, Grp(F.Id("Z")))
                ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every Λ ⊆ ℝ/ℤ, the input means that Λ is finite, contains zero, " +
                        "and cos(2π(x−y)) is rational for all real lifts x,y of members of Λ. " +
                        "Cayley realizability means that there exist a finite group G, an inverse-disjoint connection set S " +
                        "whose underlying graph is connected, a vertex u and a real time T. No commutativity or " +
                        "normality condition is imposed on the Cayley data.")),
                    Paragraph(Text("Use A_xy = 1_S(x⁻¹y) − 1_S(y⁻¹x), H = iA and U(t) = exp(−itH). " +
                        "The support of u for H has at least two distinct eigenvalues. T is the least positive real time " +
                        "with U(T)e_u = γe_u for a unit complex γ. The set Λ equals all residues t/T for which " +
                        "U(t)e_u = γe_v for some vertex v and unit γ. The Cayley column identity forces phase +1.")),
                    Paragraph(Text("The forward implication uses the subgroup restriction. The reverse implication " +
                        "uses the admissibility of every listed grid and the witnesses with least periods 2π/√3, π, " +
                        "2π/√3, π and π/√3 in the displayed order. The connected regular mixed-graph branch of " +
                        "Question 4 lies outside this result."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-2026-question-four-oriented-cayley-grids"),
                    ResolutionKind.Proved))),
        []));
}
