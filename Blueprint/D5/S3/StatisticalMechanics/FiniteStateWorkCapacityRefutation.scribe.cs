using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class FiniteStateWorkCapacityRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/FiniteStateWorkCapacityRefutation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/merhav2026individualwork");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed finite-time engine falls short of capacity on every constant tape.",
        H("Work capacity and fixed finite-time information engines"),
        Blocks(
            Describe.Lean(DescribeId.Create("class-capacity"),
                DeclarationHandle.Create(Module + ".classCapacity"),
                H("Capacity at a fixed positive resource pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "At block length m and memory budget s, each engine has finitely many stages and "
                    + "a product memory size at most s. For the first J aligned blocks, take the "
                    + "supremum of expected work in units of kT per input symbol over the entire "
                    + "class. Then take the liminf as J tends to infinity. The engine in the "
                    + "prefixwise supremum can depend on the tape and J."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("work-capacity"),
                DeclarationHandle.Create(Module + ".capacity"),
                H("Work capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Take the supremum of the fixed-resource capacities over all positive block "
                    + "lengths and memory budgets. Both suprema and the liminf are taken in the extended "
                    + "reals. This is Definition 1 with N equal to m times J."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-engine-universality-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("A single engine for every deterministic tape"),
                StatementSource.FromAuthor(Disp(ClaimBody())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "There exists a finite alphabet of size at least two, a positive block length and "
                    + "memory budget, and one finite-time engine in that class whose work-rate liminf "
                    + "equals work capacity for every deterministic one-sided tape on the alphabet. "
                    + "The engine and its normalized joint initial memory law are fixed before the tape "
                    + "and prefix length."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-engine-work-rate-gap"),
                DeclarationHandle.Create(Module + ".finiteTime_workRate_limsup_lt"),
                H("A fixed finite-time engine has a strict work-rate gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take any positive block length and finite alphabet with at least two symbols. "
                    + "Each stage has its own nonempty finite memory, a finite Gibbs-balanced generator "
                    + "at fixed dimensionless energies, and a nonnegative interaction time. The row kernel "
                    + "is its matrix exponential and each stage preserves all inactive memory coordinates. "
                    + "The reversible half-time kernel gives a uniform full-time diagonal floor equal to "
                    + "the minimum normalized Gibbs probability of the stage. For any initial joint "
                    + "memory law and deterministic one-sided tape, the limsup of mean extracted work "
                    + "per symbol in units of kT is strictly below the log alphabet size. The strict "
                    + "ceiling depends on the engine."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("constant-tape-capacity"),
                DeclarationHandle.Create(Module + ".constant_capacity"),
                H("The constant tape has full work capacity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each letter of a finite alphabet of size q at least two, the constant tape has "
                    + "dimensionless work capacity log q. For fixed block length and memory budget, "
                    + "Definition 1 takes the liminf of the prefixwise supremum over finite-time engines. "
                    + "The outer supremum ranges over positive block lengths and memory budgets. The "
                    + "finite path bound limits the prefixwise supremum by log q plus log of the memory "
                    + "budget divided by the number of input symbols.")),
                    Paragraph(Text(
                    "The lower bound uses one stage with singleton memory. The reset generator to the "
                    + "normalized Gibbs law has a finite-time kernel that mixes the identity with a "
                    + "Gibbs draw. Assign energy zero to the constant block and energy m times c to every "
                    + "other block, where c lies strictly between zero and log q. For any finite reset "
                    + "time, the equilibrium mass of the constant block can be made smaller than "
                    + "the residual identity weight by increasing m. Since every segment starts at "
                    + "the same block, the exact normalized mean work is the energy per symbol times "
                    + "the finite-time probability of leaving that block. Varying c, time and block "
                    + "length makes these rates approach log q."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-engine-capacity-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("No fixed finite-time engine attains capacity on every tape"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Seq(Open, ClaimBody(), Close)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "This is the negation of the Section 9 existential for finite alphabets of size at "
                    + "least two, positive segment lengths and positive memory budgets. On any constant "
                    + "tape, the fixed-engine liminf is at most its limsup, which is strictly below log q. "
                    + "That tape has capacity log q."))), DescribeRole.Theorem))));

    private static Formula ClaimBody()
    {
        var alphabet = F.Id("A");
        var blockLength = F.Id("m");
        var memoryBudget = F.Id("s");
        var engine = F.Id("E");
        var tape = F.Id("x");
        var prefixLength = F.Id("J");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var positiveNaturals = Seq(OpenBrace, F.Id("n"), Colon, naturals, Sp, Mid, Sp,
            D(0), Lt, F.Id("n"), CloseBrace);
        var rate = App(Name("E", "val", "workRate"), tape, prefixLength);
        var rateSequence = Seq(Open, prefixLength, Sp, Mapsto, Sp,
            Open, rate, Colon, Name("EReal"), Close, Close);
        var liminf = App(Name("Filter", "liminf"), rateSequence, Name("Filter", "atTop"));
        return Seq(Exists, Sp, alphabet, Colon, Name("Type"), Sp,
            OpenBracket, App(Name("Fintype"), alphabet), CloseBracket, Sp,
            OpenBracket, App(Name("DecidableEq"), alphabet), CloseBracket, Sp,
            OpenBracket, App(Name("Nonempty"), alphabet), CloseBracket, Comma, Sp,
            D(1), Lt, App(Name("Fintype", "card"), alphabet), Sp, Land, Sp,
            Open, Exists, Sp, blockLength, Comma, memoryBudget, Colon, positiveNaturals, Comma, Sp,
            Exists, Sp, engine, Colon, App(Name("EngineClass"), alphabet, blockLength, memoryBudget),
            Comma, Sp, Forall, Sp, tape, Colon, naturals, Sp, To, Sp, alphabet, Comma, Sp,
            liminf, Eq, App(Name("capacity"), tape), Close);
    }

    private static Formula Name(params string[] parts)
    {
        var items = new System.Collections.Generic.List<Formula>();
        foreach (var part in parts)
        {
            if (items.Count > 0)
                items.Add(Dot);
            items.Add(F.Id(part));
        }
        return Seq(Operatorname, Grp(Seq([.. items])));
    }

    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
