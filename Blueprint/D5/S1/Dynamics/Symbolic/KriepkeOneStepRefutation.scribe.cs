using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class KriepkeOneStepRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/kriepke2026onestep");
    private static readonly LibraryNoteRef InclusiveCriterion =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lyuzhengyuanhu2026shift");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conserved landscape 01*01 satisfies the one-step identity at q = 2.",
        H("Kriepke’s Open Problem 5.19"),
        Blocks(
            Describe.Lean(DescribeId.Create("one-step-claim"), DeclarationHandle.Create(Owner + "claim"),
                H("The printed equivalence"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "Open Problem 5.19 of arXiv:2611.41513v1, PDF p. 47, asks whether "
                        + "quasi-conservation with special index q is equivalent to the one-step identity. "
                        + "A is a finite list of integer offsets and a assigns a Boolean bit to each offset. "
                        + "Repeated offsets give the same test. Every finite support has such a representation. "
                        + "Definition 3.11 takes q arbitrarily in A, so the claim includes both positive and negative offsets.")),
                    Paragraph(Text(
                        "At site i, c(x) tests whether x(i + r) equals a(r) for every r in A. "
                        + "Strict quasi-conservation at q requires that c be nonconserved, "
                        + "that q belong to A, and that matches at i and i + r with r in A "
                        + "force r = q. Conservation forbids every such pair of matches.")),
                    Paragraph(Text(
                        "The predicate identity means c ∘ (id + c) = c + c⁽q⁾ ⊙ Sᑫc. "
                        + "The equality holds at every site i of every x : ℤ → Bool. "
                        + "The update adds c(x) by XOR, the shortened indicator c⁽q⁾ "
                        + "deletes offset q, and Sᑫc reads c(x) at i + q. "
                        + "The product is pointwise Boolean AND."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("one-step-result"), DeclarationHandle.Create(Owner + "result"),
                H("The conserved counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source, InclusiveCriterion),
                Blocks(
                    Paragraph(Text(
                        "The witness 01*01 has support {−2, −1, 1, 2} and takes q = 2. "
                        + "The support has four distinct offsets, contains offsets of both signs, and omits zero. "
                        + "The witness is normalized since q is positive and a(q) = 1. "
                        + "Each pair of matches separated by a support offset would prescribe opposite "
                        + "values at a shared site. Hence a match survives the update because none "
                        + "of its tested bits flips. If an output match had a flipped tested bit, "
                        + "the match that caused that flip would also survive, contradicting the same "
                        + "overlap condition. The shortened and shifted indicators require opposite "
                        + "bits at i + 1, so their product vanishes. The identity therefore holds, "
                        + "and conservation excludes strict quasi-conservation.")),
                    Paragraph(Text(
                        "Kriepke’s Table 1 already classifies 01*01 as conserved. "
                        + "The inclusive criterion of Lyu, Zheng, Yuan and Hu allows conserved landscapes. "
                        + "Their proof of Theorem 3.2 uses the one-step equation for necessity. "
                        + "Restriction to periodic configurations and Theorem A.1 give the bi-infinite "
                        + "criterion for their stated class of landscapes."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kriepke-2026-one-step-quasi-conservation"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        Formula a = F.Id("a"), q = F.Id("q"), offsets = F.Id("A");
        Formula integers = Seq(Mathbb, Grp(F.Id("Z")));
        Formula bits = Seq(Mathbb, Grp(F.Id("F")), Underscore, Grp(D(2)));
        Formula member = Seq(q, Sp, InMacro, Sp, offsets);
        Formula equivalence = new Formula.Logic(Call("strict", offsets, a, q),
            FormulaLogicOperator.Iff, Call("identity", offsets, a, q));
        Formula quantified = All("A", Seq(Operatorname, Grp(F.Id("List")), Sp, integers),
            All("a", Seq(integers, Sp, To, Sp, bits),
                All("q", integers, new Formula.Logic(member, FormulaLogicOperator.Implies, equivalence))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, quantified));
    }

    private static Formula All(string variable, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(variable), type, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
