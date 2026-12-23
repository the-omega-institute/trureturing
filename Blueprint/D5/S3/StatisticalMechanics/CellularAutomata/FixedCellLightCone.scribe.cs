using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class FixedCellLightConeDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/FixedCellLightCone";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A difference in the first private rewrite reaches neighboring sites only after it enters a public frame.",
        H("Finite propagation after a private rewrite"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("initial-rewrite-light-cone"),
                DeclarationHandle.Create(Gid + ".initial_rewrite_light_cone"),
                H("The first tick preserves public agreement and later disagreement follows mixer edges"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a site type I, a Frame is a three-bit word, a Control is "
                        + "a six-bit word, and World(I) assigns a cell to each site. A cell holds "
                        + "a past frame, a current frame, and a control. Read R(i,j) as saying "
                        + "that site i may read the current frame of j. Local(M,R) means that "
                        + "at every site i, equality of two frame arrays on all such j forces "
                        + "equality of their mixer outputs at i.")),
                    Paragraph(Text("Step is the synchronous world update with phase r and mixer M. "
                        + "Frames(w,i) is the pair of public frames at site i. The two runs start "
                        + "at w and use rewrites d and e on their first tick, respectively. At "
                        + "that tick the public frames agree everywhere because both the field "
                        + "and the force use old state. The next rewrite c is shared. At that "
                        + "tick the full cells agree away from Changed(d,e), the set of sites "
                        + "where d and e differ.")),
                    Paragraph(Text("Run applies the remaining shared rewrite list L in order. "
                        + "Cone(R,k,S) expands S k times, each time retaining the current set and adjoining "
                        + "every site that can read a member of the preceding set. Outside(i,S) "
                        + "means i is absent from S, and CellAt(w,i) reads all three slots. "
                        + "For each further update, agreement at a site and on its read "
                        + "neighborhood gives the same local state, field, and rewrite there.")),
                    Paragraph(Text("For the separate eight-site cube trace, the mixer reads the "
                        + "three neighbors obtained by toggling one coordinate. From the uniform "
                        + "vacuum, a single pulse 22 at site zero gives public activation masks "
                        + "00, 00, 01, 17, 7F, FF in hexadecimal at ticks zero through five. "
                        + "The antipodal site seven first has a nonzero current frame at tick "
                        + "five, with value three in this trace."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula sites = V("I"), phase = V("r"), mixer = V("M"), reads = V("R");
        Formula world = V("w"), firstRewrite = V("d"), otherRewrite = V("e");
        Formula shared = V("c"), rest = V("L"), site = V("i");
        var rewriteType = Arrow(sites, Call("Control"));
        var frameArray = Arrow(sites, Call("Frame"));
        var first = Step(phase, mixer, firstRewrite, world);
        var other = Step(phase, mixer, otherRewrite, world);
        var frames = All("i", sites, Equal(Call("Frames", first, site), Call("Frames", other, site)));
        var cone = Call("Cone", reads, Call("Length", rest), Call("Changed", firstRewrite, otherRewrite));
        var left = Call("Run", phase, mixer, rest, Step(phase, mixer, shared, first));
        var right = Call("Run", phase, mixer, rest, Step(phase, mixer, shared, other));
        var agreement = All("L", Call("List", rewriteType), All("i", sites,
            Implies(Call("Outside", site, cone), Equal(Call("CellAt", left, site), Call("CellAt", right, site)))));
        var runs = All("w", Call("World", sites), All("d", rewriteType, All("e", rewriteType,
            All("c", rewriteType, new Formula.Logic(frames, FormulaLogicOperator.And, agreement)))));
        return All("I", Call("Type"), All("r", Call("Perm", Call("Control")),
            All("M", Arrow(frameArray, frameArray), All("R", Arrow(sites, Arrow(sites, Call("Prop"))),
                Implies(Call("Local", mixer, reads), runs)))));
    }

    private static Formula Step(Formula phase, Formula mixer, Formula rewrite, Formula world) =>
        Call("Step", phase, mixer, rewrite, world);
    private static Formula Arrow(Formula domain, Formula output) => new Formula.TypeArrow(domain, output);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(V(name))) : new Formula.Apply(V(name), [.. args]);
    private static Formula V(string name) => F.Id(name);
}
