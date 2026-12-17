using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class AbelianWalkDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/AbelianWalk.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumRouting/jiangliuwang2026orientedcayley");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The 32 generating oriented connections give a column translation by the negative ternary displacement.",
        H("Transfer on the binary–ternary factor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("abelian-exponential"),
                DeclarationHandle.Create(Prefix + "paper_skew_walk_exp"),
                H("Order-three column displacement"),
                StatementSource.FromAuthor(Disp(Seq(
                    Exp, Open, Tau, Sp, F.Id("A"), Underscore, Grp(F.Id("D")), Close, Eq,
                    F.Id("T"), Underscore, Grp(Open, D(0), Comma, Minus, F.Id("b"), Close), Comma, Sp,
                    Tau, Eq, Frac, Grp(Pi), Grp(D(6), Sqrt, Grp(D(3)))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In D = F₂² × F₃³ take b = (1,0,0) in the ternary factor. For w = (0,0), (0,1), (1,0), (1,1) " +
                        "the corresponding vectors a_w are (0,1,0), (0,0,1), (0,1,1), (0,1,2). The connections are " +
                        "(h, (−1)^(h·w)d), with h and w binary vectors and d drawn from {a_w,b−a_w}. The index map is " +
                        "injective, the connections generate D and their negatives are disjoint from them.")),
                    Paragraph(Text("A_D is the paper’s skew adjacency with +1 at row x, column x+c for each connection c " +
                        "and −1 on its reverse. T_z sends the basis column e_x to e_(x+z).")),
                    Paragraph(Text("The four Walsh sums total 4I. Each intertwines the target-row skew matrix with four times a " +
                        "sum of two commuting skew matrices for cubic shifts. The real sine and cosine series " +
                        "give the shift by d at block time 4τ = 2π/(3√3). The two displacements sum to b. Transposing " +
                        "to the paper’s convention in (2.2) yields the displayed displacement (0,−b) at time τ."))),
                DescribeRole.Theorem)),
        []));
}
