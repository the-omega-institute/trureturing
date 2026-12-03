using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class GarciaSanchezONeillEvenMultiplicityDescentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/GarciaSanchezONeillEvenMultiplicityDescent";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/garciasanchezoneill2026irreducibledecompositions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Even-multiplicity one-step descent for Conjecture 3.9.",
            "evidence-not-specified-by-formal-manifest"),
        H("García-Sánchez and O’Neill’s Even-Multiplicity Descent"),
        Blocks(
            Definition("Numerical", "numerical", "Numerical semigroup",
                "An additive submonoid of the natural numbers is numerical when its complement is finite."),
            Definition("Irreducible", "irreducible", "Global irreducibility",
                "Whenever the intersection of two numerical semigroups equals the given submonoid, "
                + "at least one of the two equals that submonoid."),
            Definition("Decomposition", "decomposition", "Irredundant decomposition",
                "The factors form a finite set of globally irreducible numerical semigroups with "
                + "pointwise intersection equal to the target. Each factor omits a natural number "
                + "belonging to every other factor. This is equivalent to requiring every proper "
                + "subfamily to have a strictly larger intersection, since deleting additional factors "
                + "can only enlarge the intersection."),
            Definition("Length", "length", "Attained length",
                "A length is a positive natural number equal to the cardinality of some "
                + "irredundant decomposition of the target."),
            Definition("Multiplicity", "multiplicity", "Multiplicity",
                "The multiplicity is the least positive element of the additive submonoid."),
            Describe.Lean(DescribeId.Create("conjecture-3-9"),
                DeclarationHandle.Create(Module + ".conjecture_3_9"),
                H("Conjecture 3.9 of García-Sánchez and O’Neill"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let S be an additive submonoid of the natural numbers with finite complement "
                        + "and multiplicity m = 2k. For every natural length j with k < j < m, if S "
                        + "admits an irredundant decomposition of length j, it admits one of length j − 1. "
                        + "Since multiplicity is positive, the integer k in the source is a positive natural "
                        + "number. The multiplicities of the factors are unrestricted in both decompositions.")),
                    Paragraph(Text(
                        "Coverage of the target’s special gaps detects the intersection, and private special gaps "
                        + "detect irredundancy. At most two special gaps lie in any residue class modulo k. "
                        + "A singleton class uses its gap in both Boolean positions. In a two-gap class, "
                        + "twice the positive difference is a multiple of m, hence lies in S. This allows an "
                        + "irreducible replacement containing the intersection of the two old factors and omitting both gaps.")),
                    Paragraph(Text(
                        "There are at most k occupied residue classes and j old factors. First minimize a set "
                        + "of factors with fewer incident residue classes than factors over all choices of owners. "
                        + "The set is closed under incidence and has exactly one fewer internal class than factors. "
                        + "Next minimize over this set and the rooted sides that preserve coverage. "
                        + "If a second replacement omitted an edge’s crossing gap, the strictly smaller rooted "
                        + "side on that edge would preserve coverage. The crossing gap is therefore private. "
                        + "Containment of the endpoint intersections preserves each retained factor’s private gap. "
                        + "These witnesses also ensure distinct factors, giving exact length j − 1.")),
                    Paragraph(Text(
                        "The statement is the one-step descent of Conjecture 3.9 in arXiv v1. "
                        + "The complete length interval for all numerical semigroups is Conjecture 1.1. "
                        + "[Original conjecture, p. 10](https://arxiv.org/pdf/2602.00404v1#page=10) · "
                        + "[Public proof](https://github.com/the-omega-institute/trureturing/issues/36840#issuecomment-7300820972) · "
                        + "[Problem dossier](../../../../../Problems/garcia-sanchez-oneill-2026-even-multiplicity-descent.md)"))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("garcia-sanchez-oneill-2026-even-multiplicity-descent"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string id, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);
}
