using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Rewriting/TypedSK.";

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i > 0) items.AddRange([Comma, Sp]);
            items.Add(arguments[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula Binder(Formula name, Formula type) =>
        Seq(Open, name, Sp, Colon, Sp, type, Close);
    private static Formula TermVar(Formula name) => Binder(name, F.Id("Term"));
    private static Formula TypeVar(Formula name) => Binder(name, F.Id("Ty"));
    private static Formula Context => Seq(Forall, Sp, Binder(Gamma, Call("List", F.Id("Ty"))), Sp);
    private static Formula Check(Formula t) => Call("infer", Gamma, t);
    private static Formula Answer(Formula a) => Call("some", a);
    private static Formula Failure => Seq(Operatorname, Grp(F.Id("none")));

    private static DocumentBlock Result(string id, string name, string title, Formula statement, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create()
    {
        var a = F.Id("A");
        var t = F.Id("t");
        var u = F.Id("u");
        var v = F.Id("v");
        var f = F.Id("f");
        var x = F.Id("x");
        var i = Call("identity", a);
        var b = Seq(Open, a, Sp, To, Sp, a, Close);
        var c = Seq(Open, b, Sp, To, Sp, b, Close);
        var o = F.Id("O");
        var obs = F.Id("p");
        Formula Observed(Formula term) => Seq(obs, Open, Call("erase", term), Close);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Typed SK terms witness Hilbert derivations of implications.",
            H("Checking proofs with annotated S and K"),
            Blocks(
                Paragraph(Text(
                    "Types are freely built from atoms indexed by natural numbers and binary arrows. "
                    + "Equality is structural. A context is any list of types, including the empty list. "
                    + "A variable names a zero-based position. An absent position fails. "
                    + "All statements range over arbitrary contexts, terms and types of the displayed sorts.")),
                Paragraph(Text(
                    "K[A,B] has type A → B → A. S[A,B,C] has type (A → B → C) → (A → B) → A → C. "
                    + "Arrows associate to the right and applications to the left. "
                    + "Application needs a function and an argument of its exact domain type.")),
                Result("typed-sk-inference", "infer_iff", "Checking and typing coincide",
                    Seq(Context, TermVar(t), Sp, TypeVar(a), Comma, Sp, Check(t), Sp, Eq, Sp, Answer(a), Sp, Iff, Sp, Call("HasType", Gamma, t, a)),
                    "The checker recurses on terms. Success reconstructs a typing derivation by induction on syntax. "
                    + "In the other direction, induction on the four typing rules recovers the same answer."),
                Result("typed-sk-derivations", "derives_iff", "Terms witness precisely the derivable formulas",
                    Seq(Context, TypeVar(a), Comma, Sp, Call("Derives", Gamma, a), Sp, Iff, Sp, Exists, Sp, TermVar(t), Comma, Sp,
                        Check(t), Sp, Eq, Sp, Answer(a)),
                    "The proof system allows only a listed assumption, either axiom schema and modus ponens. "
                    + "An assumption supplies a list position and modus ponens builds an application. "
                    + "Conversely, forgetting positions and terms in a typing derivation gives a proof. "
                    + "Existence of a witness requires neither a unique proof nor a search procedure for proofs."),
                Result("typed-sk-preservation", "preservation", "One contraction preserves a successful answer",
                    Seq(Context, TermVar(t), Sp, TermVar(u), Sp, TypeVar(a), Comma, Sp,
                        Call("Step", t, u), Sp, Land, Sp, Check(t), Sp, Eq, Sp, Answer(a),
                        Sp, Rightarrow, Sp, Check(u), Sp, Eq, Sp, Answer(a)),
                    "K x y contracts to x and S f g x contracts to f x (g x). "
                    + "Either side of any application may take a step. Inverting the typing rules fixes the domains "
                    + "at the contracted head, and induction transports the typing through the surrounding term."),
                Result("typed-sk-self-application", "same_type_application", "Equal answers rule out application",
                    Seq(Context, TermVar(f), Sp, TermVar(x), Comma, Sp,
                        Check(f), Sp, Eq, Sp, Check(x), Sp, Rightarrow, Sp,
                        Check(Call("app", f, x)), Sp, Eq, Sp, Failure),
                    "If both checks fail then application fails. If both return the same type, success would "
                    + "identify a finite type with an arrow having that very type as domain. "
                    + "Descent along the left branch rules this out. This covers every self-application."),
                Result("typed-sk-erasure", "erasure_boundary", "One unlabelled tree has three different answers",
                    Seq(Context, TypeVar(a), Comma, Sp, Check(i), Sp, Eq, Sp, Answer(b), Sp, Land, Sp, Open, Exists, Sp, TermVar(u), Sp, TermVar(v), Comma, Sp,
                        Open, Forall, Sp, Binder(o, Call("Sort", F.Id("w"))), Sp,
                        Binder(obs, Seq(F.Id("Raw"), Sp, To, Sp, o)), Comma, Sp,
                        Observed(u), Sp, Eq, Sp, Observed(i), Sp, Land, Sp,
                        Observed(v), Sp, Eq, Sp, Observed(i), Close, Sp, Land, Sp,
                        Check(u), Sp, Eq, Sp, Answer(c), Sp, Land, Sp, b, Sp, Neq, Sp, c, Sp, Land, Sp,
                        Check(v), Sp, Eq, Sp, Failure, Close),
                    "The identity at A is S[A,A → A,A] K[A,A → A] K[A,A]. "
                    + "Taking the identity at A → A changes the answer. Replacing only the last K of the first "
                    + "term by K[A,A → A] makes the argument fail its domain check. Erasure removes exactly the "
                    + "type labels and leaves S K K in all three cases. The same three terms work for every "
                    + "observation p of the erased tree, with output in any universe w. Even at fixed context "
                    + "such an observation cannot recover the original verdict. A machine that retains annotations "
                    + "or has an additional readout needs its own analysis."))));
    }
}
