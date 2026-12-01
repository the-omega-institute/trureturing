using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Cographs;

internal sealed class CographSeidelTransferDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/SpectralGraph/Cographs/CographSeidelTransfer.";

    private static readonly LibraryNoteRef IntervalQuestion =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographseidelgap");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Composition and zero terminal sums for the scalar C-graph Seidel transfer.",
        H("The scalar Seidel transfer for C-graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cograph-seidel-transfer-append"),
                DeclarationHandle.Create(Owner + "transfer_append"),
                H("Transfers along concatenated lists"),
                StatementSource.FromAuthor(Disp(AppendFormula())),
                AssessedProvenance.FromRepo(IntervalQuestion),
                Blocks(Paragraph(Text("Write T(μ, P, s, z) for the paired updates along the list P "
                    + "from state s to state z. A step (p,q) updates (w,v) to (w′,v′) by "
                    + "(μ−1+2p)(w−w′) = 2pv and (μ+1−2q)(v′−v) = 2qw′. "
                    + "The empty transfer leaves its state fixed. Induction on the first list "
                    + "splits the transfer at its final state and also concatenates the two transfers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cograph-seidel-transfer-near-edge"),
                DeclarationHandle.Create(Owner + "singleton_near_edge"),
                H("Singleton transfers close arbitrarily near the endpoint"),
                StatementSource.FromAuthor(Disp(TerminalFormula())),
                AssessedProvenance.FromRepo(IntervalQuestion),
                Blocks(
                    Paragraph(Text("E(k) is the set of parameters for which k copies of (1,1) "
                        + "send (1,1) to a state with zero coordinate sum.")),
                    Paragraph(Text("For k ≥ 2, choose μ = √(1 + cos(π/(2k−1))⁻²). "
                        + "The singleton update has trace 2−4/(μ²−1) = 2 cos θ with "
                        + "θ = π−2π/(2k−1). The starting sum and first sum are both 2. "
                        + "The cosine recurrence gives the sum at step j as "
                        + "2 cos((j−1/2)θ)/cos(θ/2), which vanishes at j = k. "
                        + "The chosen parameters are strictly above √2 and converge to it."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(F.Id(name), [.. args]);

    private static Formula AppendFormula()
    {
        Formula u = F.Id("u");
        Formula p = F.Id("P");
        Formula q = F.Id("Q");
        Formula s = F.Id("s");
        Formula z = F.Id("z");
        Formula m = F.Id("m");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula states = Seq(real, Sp, Times, Sp, real);
        Formula blocks = Call("List", Seq(nat, Sp, Times, Sp, nat));
        return Seq(Forall, Sp, u, Sp, Colon, Sp, real, Comma, Sp, p, Sp, Colon, Sp, blocks,
            Comma, Sp, q, Sp, Colon, Sp, blocks, Comma, Sp, s, Sp, Colon, Sp, states,
            Comma, Sp, z, Sp, Colon, Sp, states, Comma, Sp,
            Call("T", u, Call("append", p, q), s, z), Sp, Leftrightarrow, Sp,
            Exists, Sp, m, Sp, Colon, Sp, states, Comma, Sp,
            Call("T", u, p, s, m), Sp, Land, Sp, Call("T", u, q, m, z));
    }

    private static Formula TerminalFormula()
    {
        Formula k = F.Id("k");
        Formula x = F.Id("x");
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula root = Seq(Sqrt, Grp(D(2)));
        return Seq(Forall, Sp, Varepsilon, Sp, Colon, Sp, real, Comma, Sp, D(0), Sp, Lt, Sp,
            Varepsilon, Sp, Rightarrow, Sp, Exists, Sp, k, Sp, Colon, Sp, nat, Comma, Sp,
            D(2), Sp, Leq, Sp, k, Sp, Land, Sp, Open, Exists, Sp, x, Sp, Colon, Sp, real, Comma, Sp,
            root, Sp, Lt, Sp, x, Sp, Land, Sp, x, Sp, Lt, Sp, root, Sp, Plus, Sp, Varepsilon,
            Sp, Land, Sp, x, Sp, InMacro, Sp, Call("E", k), Close);
    }
}
