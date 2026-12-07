using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Tomography;

internal sealed class AdaptiveQuarterObserverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Observer/Tomography/AdaptiveQuarterObserver.";

    private static Formula Statement()
    {
        Formula x = Id("x"), y = Id("y"), z = Id("z"), w = Id("w");
        Formula c = Id("c"), s = Id("s"), d = Id("d"), t = Id("t");
        Formula first = Call("Trace", x, y, z, w, c, s);
        Formula second = Call("Trace", x, y, z, w, d, t);
        Formula hypotheses = new Formula.Logic(first, FormulaLogicOperator.And, second);
        Formula unique = new Formula.Logic(Equal(c, d), FormulaLogicOperator.And, Equal(s, t));
        Formula conclusion = new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, unique);
        return new Formula.BindMany(FormulaQuantifier.ForAll,
            [Variable("x"), Variable("y"), Variable("z"), Variable("w"),
             Variable("c"), Variable("s"), Variable("d"), Variable("t")], conclusion);
    }

    private static Formula.BoundVariable Variable(string name) =>
        new(FormulaIdentifier.Create(name), Id("K"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four adaptive quadrature population means determine both coordinates of a relative rotation in an affine sinusoidal response model.",
        H("Identifying a rotation from four adaptive means"), Blocks(
            Describe.Lean(DescribeId.Create("trace"), DeclarationHandle.Create(Prefix + "Trace"),
                H("An adaptive four-mean record"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For readings x, y, z, w and proposed rotation (c,s), Trace holds when there exist a common offset o and response components a, b in the ring K satisfying a²+b²>0 and c²+s²=1. The first three means are x=o+a, y=o+b, z=o+ac+bs. If |z−x|≤|z−y| the fourth is w=o+bc−as. Otherwise it is w=o+as−bc."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("identification"), DeclarationHandle.Create(Prefix + "trace_identifies"),
                H("The four means identify both rotation coordinates"), StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Let K be a linearly ordered commutative ring with strictly order-compatible ring operations. Suppose two proposed rotations (c,s) and (d,t) fit the same four means x,y,z,w. Each fit may choose its own offset o and components a,b, held fixed across that fit. Each requires a²+b²>0 and unit rotation coordinates. Both use x=o+a, y=o+b, z=o+ac+bs and the adaptive fourth mean o+bc−as if |z−x|≤|z−y|, or o+as−bc otherwise, with the corresponding coordinates substituted in each fit. Then c=d and s=t.")),
                    Paragraph(Text("On the first branch put v=y+w−x−z and u=z+w−x−y. The observations give (v²+u²)c=v²−u² and (v²+u²)s=2vu. A nonzero common factor determines both coordinates by cancellation. If the factor vanishes, z=y and w=x. The branch condition forces x=y, and the unchanged nonzero response forces (c,s)=(1,0). On the other branch, interchanging the reference components and the rotation coordinates reduces to the first algebraic identities; the strict branch inequality excludes the zero factor.")),
                    Paragraph(Text("The readings are population means for two paths measured by one stationary detector under calibrated quarter-turn controls. In a programmable gate implementation, after sampling an address one may keep the left label fixed and permute the right label (u,v,w) to (u,−w,v), which maps (J,K) to (−K,J). The inverse permutation implements the opposite turn. This requires access to the sampled address before the gate is selected. Within a single fiber the eight right rotors supply only the pure right phases 0 and π. The derivation and exact rational examples are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7294551316."))),
                DescribeRole.Theorem))));
}
