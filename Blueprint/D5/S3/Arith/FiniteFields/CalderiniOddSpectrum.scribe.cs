using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class CalderiniOddSpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FiniteFields/CalderiniOddSpectrum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/calderini2026quinticinverse");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The differential spectrum of inverse plus fifth power over fields of odd binary degree.",
        H("Calderini's odd-degree differential spectrum"),
        Blocks(
            Definition("inversePlusFifth", "The perturbed inverse",
                "On a field F, set f(x) = x⁻¹ + x⁵, with f(0) = 0."),
            Definition("fiberSize", "A difference fiber",
                "For a unit a and any b in F, count the inputs x with f(x+a) + f(x) = b."),
            Definition("multiplicity", "The spectrum multiplicity",
                "For a natural number k, count the ordered pairs (a,b) in Fˣ × F with fiber size k."),
            Describe.Lean(DescribeId.Create("calderini-odd-spectrum-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Exact spectrum for every odd degree at least three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let m ≥ 3 be odd and let F be any field with q = 2ᵐ elements. "
                        + "The multiplicities are ω₂ = 2^(2m−2), ω₄ = 2^(m−2)(2^(m−1)−1), "
                        + "and ω₀ = (q−1)q − ω₂ − ω₄. All other multiplicities vanish. "
                        + "This is the spectrum conjectured in Remark 8.10 of arXiv:2612.04615v1 "
                        + "and repeated in question (5) of its final list.")),
                    Paragraph(Text("Write y = x/a, c = a⁻⁶, d = a⁻⁵b + 1, and s = y²+y. "
                        + "The label change is bijective since 6 is coprime to q−1. "
                        + "The map from y to s is two-to-one onto the trace-zero elements. "
                        + "Each nonzero trace-zero root of s³+s²+ds+c contributes two inputs, "
                        + "and the inputs y = 0,1 contribute two when d = c.")),
                    Paragraph(Text("For d = c the cubic is (X+1)(X²+c), so a four-element fiber "
                        + "corresponds to the unique nonzero trace-zero element with square c. "
                        + "Otherwise the four-element fiber gives two distinct trace-zero roots u,v. "
                        + "They determine the trace-one third root w = 1+u+v and the coefficients "
                        + "c = uvw and d = uv+uw+vw. Thus the four-element fibers correspond to "
                        + "single elements and two-element subsets of the nonzero trace-zero set.")),
                    Paragraph(Text("That set has h = q/2−1 elements, so ω₄ = h + choose(h,2). "
                        + "Every input and every nonzero difference determine one output difference. "
                        + "This gives 2ω₂ + 4ω₄ = (q−1)q. Counting the ordered difference pairs "
                        + "gives ω₀."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("calderini-odd-degree-differential-spectrum"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create("calderini-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
