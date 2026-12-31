using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitRefreshDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitRefresh.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finitely many reversible refreshes guarantee a pointwise lower bound within any prescribed tolerance.",
        H("A lower bound on logarithmic reward from finite reversible refreshes"),
        Blocks(
            Paragraph(Text(
                "Let B be a finite nonempty alphabet with decidable equality and M = |B|. "
                + "Take π : B → ℝ with π(b) > 0 everywhere and ∑ᵦ π(b) = 1. "
                + "For any η > 0 we seek a positive number n of stages, a common finite "
                + "duration T ≥ 0 and generators Hᵢ on B × Fin 1, indexed by i ∈ Fin n. Each generator has nonnegative off-diagonal rates, zero row sums and detailed balance with weights exp(−energy). In the formula pi, eta and phi stand for π, η and φ, and sum(B,pi) sums the law over B.")),
            Paragraph(Text(
                "Let R be any finite type with decidable equality and X = B × R. "
                + "Write P and E for arbitrary families of real transition entries on "
                + "X × X and real energies on X, respectively, indexed by Fin (n+1). "
                + "Stage zero is unrestricted. For each i ∈ Fin n require nonnegative "
                + "entries at stage i+1 and Eᵢ₊₁(z) = Hᵢ.energy(z₁,0).")),
            Paragraph(Text(
                "The physical row Pᵢ₊₁((x,u),(y,v)) equals the ((x,0),(y,0)) entry "
                + "of exp(T Hᵢ.rates) when u = v and zero otherwise. Thus memory is "
                + "preserved. For any φ : R → ℝ start with Wₙ(x,u) = −φ(u) and compute "
                + "Wᵢ(z) = ∑w Pᵢ₊₁(z,w)(Eᵢ₊₁(w) − Eᵢ₊₁(z) + Wᵢ₊₁(w)) backwards.")),
            Describe.Lean(DescribeId.Create("refresh"), DeclarationHandle.Create(Prefix + "exists_refresh_tail"),
                H("A uniform lower bound for the entire refresh tail"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Interpolate pᵢ = (1 − i/n)π + (i/n)U towards U(b) = 1/M. "
                        + "Choose d > 0 below both endpoints coordinatewise. Every intermediate "
                        + "law retains this floor. Give stage i+1 energy −log pᵢ and rates "
                        + "Kᵢ − I, where every row of Kᵢ is pᵢ. Detailed balance holds. "
                        + "Idempotence gives the physical block row μ = e⁻ᵀδₓ + (1 − e⁻ᵀ)pᵢ.")),
                    Paragraph(Text(
                        "Under pᵢ the mean of log pᵢ₊₁ − log pᵢ is −D(pᵢ‖pᵢ₊₁). "
                        + "Using log t ≤ t − 1 and ∑ᵦ(π(b) − U(b))² ≤ 2 bounds this "
                        + "divergence by 2/(n²d). Replacing pᵢ by μ costs at most "
                        + "2e⁻ᵀ/(nd), since their ℓ¹ distance is at most 2e⁻ᵀ and "
                        + "each logarithmic increment has magnitude at most 1/(nd).")),
                    Paragraph(Text(
                        "Set ε = 2/(n²d) + 2e⁻ᵀ/(nd). Backward induction gives "
                        + "Wᵢ(x,u) ≥ log M + log pᵢ(x) − (n−i)ε − φ(u), with equality "
                        + "at i = n. Choose n > 4/(ηd) and T = log n. Then "
                        + "nε = 4/(nd) < η. The same generators work for every incoming "
                        + "state, finite memory type, unrestricted stage-zero data and terminal potential. The bound concerns the refresh suffix alone."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var B = F.Id("B");
        var R = F.Id("R");
        var pi = F.Id("pi");
        var eta = F.Id("eta");
        var n = F.Id("n");
        var T = F.Id("T");
        var Hs = F.Id("H");
        var P = F.Id("P");
        var E = F.Id("E");
        var phi = F.Id("phi");
        var i = F.Id("i");
        var b = F.Id("b");
        var x = F.Id("x");
        var y = F.Id("y");
        var u = F.Id("u");
        var v = F.Id("v");
        var z = F.Id("z");
        var w = F.Id("w");

        var real = Seq(Mathbb, Grp(F.Id("R")));
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var X = App("Prod", B, R);
        var singleton = App("Fin", D(1));
        var stages = App("Fin", n);
        var indices = App("Fin", App("succ", n));
        var generators = App("Generator", App("Prod", B, singleton));
        var j = App("succ", i);
        var hi = App("H", i);

        var positive = All("b", B, Lt(D(0), App("pi", b)));
        var normalized = Eq(App("sum", B, pi), D(1));

        var nonnegative = All("i", stages,
            All("z", X, All("w", X,
                Le(D(0), App("P", j, z, w)))));

        var energy = All("i", stages, All("z", X,
            Eq(App("E", j, z),
                App("energy", hi, App("pair", App("fst", z), D(0))))));

        var kernel = App("exp", App("smul", T, App("rates", hi)));
        var entry = App("entry", kernel,
            App("pair", x, D(0)), App("pair", y, D(0)));
        var row = Eq(
            App("P", j, App("pair", x, u), App("pair", y, v)),
            App("ite", Eq(u, v), entry, D(0)));
        var physical = All("i", stages,
            All("x", B, All("u", R, All("y", B, All("v", R, row)))));

        var reward = App("add",
            App("log", App("card", B)),
            App("log", App("pi", App("fst", z))));
        var lower = App("sub", App("sub", reward, eta),
            App("phi", App("snd", z)));
        var conclusion = All("phi", App("Fun", R, real),
            All("z", X, Le(lower, App("W", D(0), z))));

        var tail = All("R", F.Id("FiniteDecidableTypes"),
            All("P", App("Fun", indices, App("Fun", X, App("Fun", X, real))),
            All("E", App("Fun", indices, App("Fun", X, real)),
                Implies(nonnegative,
                    Implies(energy, Implies(physical, conclusion))))));

        var witnesses = Exists("n", nat,
            Exists("T", real,
            Exists("H", App("Fun", stages, generators),
                And(Lt(D(0), n), And(Le(D(0), T), tail)))));

        return Disp(All("B", F.Id("FiniteNonemptyDecidableTypes"),
            All("pi", App("Fun", B, real),
                Implies(positive, Implies(normalized,
                    All("eta", real, Implies(Lt(D(0), eta), witnesses)))))));
    }

    private static Formula App(string name, params Formula[] args) =>
        new Formula.Apply(F.Id(name), [.. args]);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            domain, body);
    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name),
            domain, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
