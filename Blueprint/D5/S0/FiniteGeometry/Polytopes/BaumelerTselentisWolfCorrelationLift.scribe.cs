using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.Polytopes;

internal sealed class BaumelerTselentisWolfCorrelationLiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/Polytopes/BaumelerTselentisWolfCorrelationLift";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/FiniteGeometry/baumelertselentiswolf2025graphical");
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula ClaimBody()
    {
        var n = F.Id("n");
        return Seq(Forall, Sp, n, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            D(2), Leq, Sp, n, Implies, Sp, Call("causal", n), Eq, Call("literallyWeak", n));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal graph-facet lift excludes a causal single-arc law.",
        H("Weak and definite causal correlations"), Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("The equality asked in Section 6"),
                StatementSource.FromAuthor(Disp(Seq(Operatorname, Grp(F.Id("claim")), Iff, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Each ordered pair of distinct parties is a public sender–receiver label. The two real entries per arc give the probability of output zero for the two possible inputs. Output one has complementary probability.")),
                    Paragraph(Text("Definition 7, Eq. (37), uses a probability distribution on first parties. On each arc the output law is a mixture of an input-independent law and an input-indexed law, with first weight shared by all arcs with that receiver.")),
                    Paragraph(Text("The weak set is the probability box intersected with every signed lift of every facet inequality of the Definition 13 graph polytope. Validity, a nonzero normal, a nonempty tight face and codimension one specify the graph facets. The graph set has lower bounds, upper bounds for at least three parties, and every kefalopoda inequality."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("A two-party counterexample"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each arc, the origin and the unit vectors on the other arcs span the zero-coordinate hyperplane and lie in the tight face of its lower bound. In the two-party witness, party zero is first and the probability of output zero on its outgoing arc is one at input zero and zero at input one. All other probabilities of output zero vanish. A negative sign on the selected arc lifts the lower bound to the impossible inequality 1 ≤ 0."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("baumeler-tselentis-wolf-2025-correlation-lift"),
                    ResolutionKind.Refuted)))));
}
