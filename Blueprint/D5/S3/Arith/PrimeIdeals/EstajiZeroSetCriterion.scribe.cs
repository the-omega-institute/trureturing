using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimeIdeals;

internal sealed class EstajiZeroSetCriterionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/estaji2026nabsorbingideals");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The zero-set criterion for Estaji's Problems 6.2 and 6.3.",
        H("When a finite principal intersection has z-closure Q"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("principal-intersection-zero-set-criterion"),
                DeclarationHandle.Create(
                    "D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion."
                        + "zClosure_inf_iInf_span_singleton_eq_iff"),
                H("The generator zero sets must lie in the common zero set"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("I"), Underscore, Grp(F.Id("z")), Sp, Eq, Sp, F.Id("Q"), Sp, Iff, Sp,
                    Cup, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp,
                        F.Id("Fin"), Open, F.Id("k"), Close), Sp,
                    F.Id("Z"), Open, F.Id("f"), Underscore, Grp(F.Id("i")), Close, Sp,
                    Subseteq, Sp, F.Id("K"), Open, F.Id("Q"), Close, Dot))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take any topological space X, a z-ideal Q of real-valued continuous "
                        + "functions on X, and a family f indexed by Fin(k) for any natural k. "
                        + "Let I be the intersection of Q with the singleton spans of the "
                        + "generators. Write Z for the zero set of a function, K(Q) for the "
                        + "intersection of the zero sets of all members of Q, and I_z for the "
                        + "functions h such that some g in I has Z(g) contained in Z(h).")),
                    Paragraph(Text(
                        "A closure witness is divisible by every generator, so every generator "
                        + "zero set lies in the zero set of the function it witnesses. The "
                        + "z-ideal property also puts the witnessed function in Q. Conversely, "
                        + "for a member h of Q vanishing on all generator zero sets, multiply "
                        + "h by the product of the generators. This function belongs to I and "
                        + "has exactly the zero set of h. The empty product is one, and the "
                        + "criterion holds for the empty family.")),
                    Paragraph(Text(
                        "Problem 6.2 uses the stated prime intersection as Q. The same formula "
                        + "answers Problem 6.3 on spaces without first-countability. This "
                        + "equivalence uses the z-ideal property for Q alone."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("estaji-problems-6-2-6-3"),
                    ResolutionKind.Proved)))));
}
