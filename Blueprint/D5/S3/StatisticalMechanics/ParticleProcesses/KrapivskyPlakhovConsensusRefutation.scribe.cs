using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.ParticleProcesses;

internal sealed class KrapivskyPlakhovConsensusRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/ParticleProcesses/KrapivskyPlakhovConsensusRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/krapivskyplakhov2025consensus");
    private static readonly LibraryNoteRef Matching =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/shietal2015gossip");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Wagner graph admits finite-time consensus almost surely under independent uniform edge sampling, refuting spanning-cube necessity at eight vertices.",
        H("Finite consensus on the Wagner graph"),
        Blocks(
            Describe.Lean(DescribeId.Create("krapivsky-plakhov-necessity"),
                DeclarationHandle.Create(Prefix + "claim"), H("Spanning-cube necessity at eight vertices"),
                StatementSource.FromAuthor(ClaimFormula()), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In arXiv v3, §VII, p. 8, Krapivsky and Plakhov assert that finite-time consensus is never reached for the other connected graphs on a power of two vertices. At eight vertices, the source implies probability zero on each connected graph lacking a spanning three-dimensional cube. A spanning cube is a vertex bijection taking every cube edge to a graph edge. General position follows equation (3), p. 2. For each integer vector z, vanishing of both the sum of its entries and their scalar product with x implies that every entry of z is zero. The law samples unordered edges independently and uniformly. Reaching consensus means equality of all vertex opinions at some finite draw count."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("krapivsky-plakhov-refutation"),
                DeclarationHandle.Create(Prefix + "result"), H("Refutation on eight vertices"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source, Matching),
                Blocks(
                    Paragraph(Text("The witness is the repository's Wagner graph with the vertices relabelled. Its twelve edges are the cycles 0–1–2–3–0 and 4–5–6–7–4, joined by 04, 15, 27 and 36. The cycles and matching give connectivity. A spanning cube would exhaust the twelve edges and give a two-colouring. The five-cycle 0–1–2–7–4–0 rules out that colouring.")),
                    Paragraph(Text("The word 01, 23, 12, 30, 45, 67, 56, 74, 04, 15, 27, 36 assigns the global mean to each vertex from every real initial state. Its first eight updates average the two squares separately. Its final four match all vertices across the squares. This uses the arbitrary matching construction described by Shi, Li, Mikael Johansson and Karl H. Johansson in §2.4, pp. 8–9.")),
                    Paragraph(Text("The probability space groups consecutive iid draws into independent blocks of length twelve. The word has probability 12 to the power minus 12 in each block. The second Borel–Cantelli lemma gives an almost-sure occurrence and the end of that block works simultaneously for all initial states. For a general-position witness take entries given by the first eight powers of the base-two Liouville number. A vanishing integer scalar product would give an integer polynomial vanishing at a transcendental number, so every coefficient is zero."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("krapivsky-plakhov-2025-spanning-cube-necessity"), ResolutionKind.Refuted)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula ClaimFormula()
    {
        Formula g = F.Id("G"), x = F.Id("x"), tape = F.Id("omega");
        var eventSet = Seq(OpenBrace, tape, Sp, Mid, Sp, Call("ReachesConsensus", x, tape), CloseBrace);
        var zero = new Formula.Relation(Call("tapeLaw", g, eventSet), FormulaRelationOperator.Equal, D(0));
        return Disp(All("G", Call("SimpleGraph", Call("Fin", D(8))),
            Imp(Call("Connected", g), Imp(new Formula.Not(Call("HasSpanningCube", g)),
                All("x", Named("State"), Imp(Call("GeneralPosition", x), zero))))));
    }
}
