using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class ProjectorsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/Projectors.";
    private static readonly LibraryNoteRef Viren =
        LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Dirichlet sine projectors resolve the identity and path reversal. The sum of their entrywise squares has an explicit formula.",
        H("Path sine projectors"),
        Blocks(
            Paragraph(Text("Let N be the number of vertices and put q = N + 1. The modes and vertices run from 1 through N in the formulas, corresponding to Lean indices in Fin N plus one. Write E_r for the outer product of the sine mode with entries sqrt(2/q) sin(r u pi/q), I for the identity, R for the permutation with entry one exactly when u + v = q, and J for the all-ones matrix. These identities hold for every N, including even N. Viren states the source results for q ≥ 3.")),
            Identity("path-projector-completeness", "sum_projectors", "Resolution of the identity",
                Eq(OverModes(Mode()), F.Id("I")),
                "The product of two sines is half the difference of cosines at the difference and sum of the two vertex labels. The finite cosine sums cancel for distinct labels. For equal labels the sine product sum is q/2, which cancels the projector factor 2/q. Viren uses this resolution at the start of the proof of Lemma 2.4(a)."),
            Identity("path-projector-reversal", "sum_signed_projectors", "Resolution of reversal",
                Eq(OverModes(Mul(new Formula.Power(Seq(Open, new Formula.Negate(D(1)), Close),
                    Sub(F.Id("r"), D(1))), Mode())), F.Id("R")),
                "Reversing one vertex replaces its sine argument x by r pi minus x. This multiplies the sine by the sign (-1) to the power r-1. Apply the identity resolution with one vertex reversed. The proof of Viren’s Lemma 2.4(a) gives this signed sum with the equivalent exponent r+1."),
            Identity("path-projector-hadamard-squares", "sum_hadamard_sq_projectors",
                "Sum of the Hadamard squares",
                Eq(OverModes(Call("Hadamard", Mode(), Mode())),
                    Frac(Add(F.Id("J"), Frac(Add(F.Id("I"), F.Id("R")), D(2))), F.Id("q"))),
                "Expanding the squared sines gives double-angle cosines. Their sum over modes is N if the corresponding integer frequency is divisible by q and minus one otherwise. For the difference of vertex labels, divisibility occurs exactly at equal vertices. For their sum, it occurs exactly at reversed vertices. The individual labels lie strictly between zero and q. This is the formula for D₀ in Viren’s Lemma 2.4(c)."))));

    private static DocumentBlock Identity(string id, string declaration, string title, Formula formula,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromLiterature(Viren),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    private static Formula Mode() => new Formula.Subscript(F.Id("E"), F.Id("r"));
    private static Formula OverModes(Formula body) =>
        Seq(new Formula.Subscript(F.Sum, Seq(D(1), Sp, Leq, Sp, F.Id("r"), Sp, Leq, Sp, F.Id("N"))), Sp, body);
    private static Formula Call(string name, params Formula[] values) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. values]);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Frac(Formula a, Formula b) => new Formula.Fraction(a, b);
}
